-- Prove2me | solution 1 for KStar.TotallyRealRoots.length_twistInvOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:03:57.336962+00:00
-- url     : https://prove2.me/submissions/dd2a663b-6336-4765-a3d5-3b62bb7d3c4e

import Definitions.hex_92.hex_b1.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_FinrankAdjoinRootsEqRootDeg
import Definitions.hex_11.hex_ee.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_GalAbelian
import Definitions.hex_b5.hex_5b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_SumArith
import Definitions.hex_6d.hex_7f.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_Generate
import Definitions.hex_cb.hex_5e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_EqOneOfMemPrincOne
import Definitions.hex_ee.hex_23.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IrreducibleSpans_CostCond
import Definitions.hex_9f.hex_dc.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_LengthFrac
import Definitions.hex_80.hex_8b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_RestrictScalarsTwistInvOver
import Theorems.hex_14.hex_e8.Thm_KStar_TotallyRealRoots_mem_twistInvOver
import Theorems.hex_99.hex_8f.Thm_KStar_TotallyRealRoots_length_torsionBy_fracMod
import Theorems.hex_1a.hex_27.Thm_KStar_TotallyRealRoots_length_twistInvOver_of_eq
import Theorems.hex_51.hex_9e.Thm_KStar_TotallyRealRoots_le_nu_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace KStar.TotallyRealRoots
open IsDiscreteValuationRing
variable (l : ℕ) [Fact l.Prime] (O : Type*) [CommRing O] [Algebra ℤ_[l] O]
variable {l O}
private theorem torsionBy_pow_le_twistInvOver (A : Type*) [AddCommGroup A] [Module O A] {U : Subgroup ℤ_[l]ˣ}
    {tr n : ℕ} (h : (n : ℕ∞) ≤ nu l U tr) :
    Submodule.torsionBy O A ((l : O) ^ n) ≤ twistInvOver l O A U tr := by
  intro x hx
  rw [Submodule.mem_torsionBy_iff] at hx
  rw [mem_twistInvOver]
  intro u hu
  obtain ⟨c, hc⟩ := le_nu_iff.mp h u hu
  have e : (algebraMap ℤ_[l] O (u : ℤ_[l])) ^ tr - 1 = (l : O) ^ n * algebraMap ℤ_[l] O c := by
    rw [← map_pow, ← map_one (algebraMap ℤ_[l] O), ← map_sub, hc, map_mul, map_pow, map_natCast]
  have e2 : ((algebraMap ℤ_[l] O (u : ℤ_[l])) ^ tr) • x =
      x + ((algebraMap ℤ_[l] O (u : ℤ_[l])) ^ tr - 1) • x := by
    rw [sub_smul, one_smul]
    abel
  rw [e2, e, mul_comm, mul_smul, hx, smul_zero, add_zero]
variable [IsDomain O] [IsDiscreteValuationRing O]
  (K : Type*) [Field K] [Algebra O K] [IsFractionRing O K]
end KStar.TotallyRealRoots
end

set_option autoImplicit false
open KStar KStar.TotallyRealRoots
open IsDiscreteValuationRing
variable (l : ℕ) [Fact l.Prime] (O : Type*) [CommRing O] [Algebra ℤ_[l] O]
variable {l O}
variable [IsDomain O] [IsDiscreteValuationRing O]
  (K : Type*) [Field K] [Algebra O K] [IsFractionRing O K]
namespace KStar.TotallyRealRoots
theorem _root_.solution (hl : ¬ IsUnit (l : O)) (U : Subgroup ℤ_[l]ˣ) (tr : ℕ) :
    Module.length O (twistInvOver l O (Selmer.FracMod O K) U tr) =
      nu l U tr * addVal O (l : O) := by
  by_cases htop : nu l U tr = ⊤
  · have hv : addVal O (l : O) ≠ 0 := by
      rw [Ne, addVal_eq_zero_iff]
      exact hl
    rw [htop, ENat.top_mul hv, ENat.eq_top_iff_forall_ge]
    intro m
    have hle : Submodule.torsionBy O (Selmer.FracMod O K) ((l : O) ^ m) ≤
        twistInvOver l O (Selmer.FracMod O K) U tr :=
      torsionBy_pow_le_twistInvOver _ (by rw [htop]; exact le_top)
    calc (m : ℕ∞) ≤ (m : ℕ∞) * addVal O (l : O) :=
          le_mul_of_one_le_right (by positivity) (ENat.one_le_iff_ne_zero.mpr hv)
      _ = Module.length O (Submodule.torsionBy O (Selmer.FracMod O K) ((l : O) ^ m)) := by
          rw [length_torsionBy_fracMod K, addVal_pow, nsmul_eq_mul]
      _ ≤ _ := Module.length_le_of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
    rw [length_twistInvOver_of_eq K hn.symm, ← hn]
end KStar.TotallyRealRoots
