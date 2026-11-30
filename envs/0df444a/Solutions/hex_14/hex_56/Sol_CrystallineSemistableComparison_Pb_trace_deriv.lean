-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.trace_deriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:59:30.367032+00:00
-- url     : https://prove2.me/submissions/74812f77-ec64-46e5-8ff7-f83574200a36

import Mathlib
import Definitions.hex_f0.hex_e0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_RaTpowSinglePow
import Definitions.hex_7c.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivationCommutesWithTraceStatement
import Definitions.hex_aa.hex_fb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ResidFinPf
import Definitions.hex_7a.hex_7b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_TorusMemFldF
import Theorems.hex_b6.hex_a6.Thm_CrystallineSemistableComparison_Pb_frac_deriv
import Theorems.hex_4a.hex_5f.Thm_GlobalTheory_T_derivation_commutes_with_trace


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
variable {K : Type} [Field K] {R : Type} [CommRing R] [IsDomain R] [Algebra K R] {n : ℕ}
namespace CrystallineSemistableComparison.Pb
theorem _root_.solution [CharZero K] (t : Fin (n + 1) → Rˣ) [FiniteDimensional (fldF K t) (FractionRing R)] (D : Derivation K R R)
    (hD : ∀ j, D (t j : R) ∈ Set.range (algebraMap K R)) (y b : R) (hb : b ∈ torusS K t Finset.univ)
    (hy : algebraMap (fldF K t) (FractionRing R)
      (Algebra.trace (fldF K t) (FractionRing R) (algebraMap R (FractionRing R) y)) = algebraMap R (FractionRing R) b) :
    algebraMap (fldF K t) (FractionRing R)
      (Algebra.trace (fldF K t) (FractionRing R) (algebraMap R (FractionRing R) (D y))) =
        algebraMap R (FractionRing R) (D b) := by
  obtain ⟨Dl, hDl⟩ := frac_deriv D

  have hF : ∀ x ∈ fldF K t, Dl x ∈ fldF K t := fun x hx => by
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      obtain ⟨c, hc⟩ := hD j
      rw [hDl, ← hc, ← IsScalarTower.algebraMap_apply]
      exact IntermediateField.algebraMap_mem _ c
    | algebraMap c =>
      rw [Derivation.map_algebraMap]
      exact zero_mem _
    | add x y _ _ hx hy =>
      rw [map_add]
      exact add_mem hx hy
    | inv x hx0 hx =>
      rw [Derivation.leibniz_inv, smul_eq_mul]
      exact mul_mem (neg_mem (pow_mem (inv_mem hx0) 2)) hx
    | mul x y hx0 hy0 hx hy =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (mul_mem hx0 hy) (mul_mem hy0 hx)
  let e : fldF K t →ₗ[K] fldF K t :=
    { toFun := fun x => ⟨Dl (x : FractionRing R), hF _ x.2⟩
      map_add' := fun x y => Subtype.ext (map_add Dl (x : FractionRing R) y)
      map_smul' := fun c x => Subtype.ext (Dl.map_smul c (x : FractionRing R)) }
  let D0 : Derivation K (fldF K t) (fldF K t) :=
    Derivation.mk' e fun x y => Subtype.ext (by
      change Dl ((x : FractionRing R) * y) = (x : FractionRing R) * Dl (y : FractionRing R) +
        (y : FractionRing R) * Dl (x : FractionRing R)
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul])
  have hD0 : ∀ x : fldF K t, Dl (algebraMap (fldF K t) (FractionRing R) x) =
      algebraMap (fldF K t) (FractionRing R) (D0 x) := fun _ => rfl
  have key := GlobalTheory.T.derivation_commutes_with_trace K (fldF K t) (FractionRing R) Dl D0 hD0 (algebraMap R (FractionRing R) y)
  rw [← hDl, ← key, ← hD0, hy, hDl]
end CrystallineSemistableComparison.Pb
