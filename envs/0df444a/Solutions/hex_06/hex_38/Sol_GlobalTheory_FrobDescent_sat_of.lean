-- Prove2me | solution 1 for GlobalTheory.FrobDescent.sat_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:19:15.654628+00:00
-- url     : https://prove2.me/submissions/4d1f42ff-69a7-41a9-abd0-5f9b9be2c864

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
import Definitions.hex_fa.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RootEqOfNormLt
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
import Definitions.hex_aa.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicLevelSubgroupMemWachSubgroups
import Definitions.hex_8d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InclWFrobIter
import Definitions.hex_60.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfFrobeniusEquationCyclotomicFixed
import Theorems.hex_22.hex_0b.Thm_GlobalTheory_FrobDescent_eq_natCast_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_43.hex_e0.Thm_GlobalTheory_Decompl_Near_of_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Decompl
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FrobDescent
open GlobalTheory.TorsionBoundCompare PowerSeries
variable {O E A R : Type} [CommRing O] [CommRing E] [CommRing A] [CommRing R] {n p : ℕ}
variable {ι : A →+* R} {t : R} {σ : LetA O n →+* R}
variable {a : LetA O n →+* E} {io : E →+* R}
namespace GlobalTheory.FrobDescent
theorem _root_.solution (hπ : IsUnit (a letπ))
    (hd : ∀ e : E, ∃ f k e', e * a (letπ ^ k) - a f = (p : E) * e')
    (hc : ∀ m f, Near ι p t m (io (a f)) → ∀ i, ∀ j < m, (p : O) ∣ coeff j (f i))
    (e : E) (r : R) (h : io e = (p : R) * r) : ∃ e', e = (p : E) * e' := by
  obtain ⟨f, k, e', hf⟩ := hd e
  have h1 := congrArg io hf
  rw [map_sub, map_mul, map_mul, map_natCast, h] at h1
  have h2 : io (a f) = (p : R) * (r * io (a (letπ ^ k)) - io e') := by linear_combination -h1
  obtain ⟨b, rfl⟩ := eq_natCast_mul (p := p) f fun i j =>
    hc (j + 1) f (h2 ▸ Near.of_mul _ _) i j (Nat.lt_succ_self j)
  rw [map_mul, map_natCast, map_pow] at hf
  obtain ⟨u, hu⟩ := (hπ.pow k).exists_right_inv
  exact ⟨(e' + a b) * u, by linear_combination u * hf - e * hu⟩
end GlobalTheory.FrobDescent
