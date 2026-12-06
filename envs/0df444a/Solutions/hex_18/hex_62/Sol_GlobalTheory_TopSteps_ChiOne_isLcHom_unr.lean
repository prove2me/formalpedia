-- Prove2me | solution 1 for GlobalTheory.TopSteps.ChiOne.isLcHom_unr
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:38:43.70186+00:00
-- url     : https://prove2.me/submissions/70293351-452c-4165-b74c-4a9e4d3ebc6f

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_87.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusGenDegreeHomToZlStatement
import Definitions.hex_0e.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClsEqHomModInertia

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TopSteps GlobalTheory.TopSteps.ChiOne
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open ReciprocityTheory.Def (Z1 H1)
open GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleCharUnramified GlobalTheory.IndefiniteRowSideFullHecke.InvariantsVanishing
variable {G : Type} [Group G] [TopologicalSpace G] {Qp LL O : Type} [Field Qp] [Field LL]
    [Algebra Qp LL] [CommRing O] [Algebra O LL] [TopologicalSpace LL] (Γ : GalData G Qp LL O)
variable {X X' : Type} [AddCommGroup X] [Module O X] [AddCommGroup X'] [Module O X']
theorem solution {l : ℕ} [Fact l.Prime] [Algebra ℤ_[l] O] [Finite X] (ν : G →* Multiplicative ℤ_[l])
    (hν : Continuous ν) (x : X) : IsLcHom (fun g => algebraMap ℤ_[l] O (Multiplicative.toAdd (ν g)) • x) := by
  refine ⟨?_, fun g h => by simp only [map_mul, toAdd_mul, map_add, add_smul]⟩
  have hadd : ∀ s t : ℤ_[l], algebraMap ℤ_[l] O (s + t) • x =
      algebraMap ℤ_[l] O s • x + algebraMap ℤ_[l] O t • x := fun s t => by
    rw [map_add, add_smul]
  have hN0 : Nat.card X ≠ 0 := Nat.card_pos.ne'
  obtain ⟨e, m, hm, hNe⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN0 l (Fact.out : l.Prime).one_lt.ne'
  have hmu : IsUnit (m : ℤ_[l]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hm)
  obtain ⟨u, hu⟩ := hmu
  have hkill : ∀ w : ℤ_[l], algebraMap ℤ_[l] O ((l : ℤ_[l]) ^ e * w) • x = 0 := by
    intro w
    have hw : ((l : ℤ_[l]) ^ e * w) = ((Nat.card X : ℕ) : ℤ_[l]) * ((↑u⁻¹ : ℤ_[l]) * w) := by
      rw [hNe, Nat.cast_mul, Nat.cast_pow, ← hu, mul_assoc, ← mul_assoc (u : ℤ_[l]), Units.mul_inv, one_mul]
    rw [hw, map_mul, map_natCast, mul_smul, Nat.cast_smul_eq_nsmul, card_nsmul_eq_zero']
  have hlc : IsLocallyConstant (fun t : ℤ_[l] => algebraMap ℤ_[l] O t • x) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    have hpos : (0 : ℝ) < (l : ℝ) ^ (-(e : ℤ)) :=
      zpow_pos (by exact_mod_cast (Fact.out : l.Prime).pos) _
    filter_upwards [Metric.closedBall_mem_nhds t hpos] with s hs
    rw [Metric.mem_closedBall, dist_eq_norm] at hs
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 ((PadicInt.norm_le_pow_iff_mem_span_pow (s - t) e).1 hs)
    have hst : s = t + (l : ℤ_[l]) ^ e * w := by rw [mul_comm, hw]; ring
    show algebraMap ℤ_[l] O s • x = algebraMap ℤ_[l] O t • x
    rw [hst, hadd, hkill, add_zero]
  exact hlc.comp_continuous (continuous_toAdd.comp hν)
