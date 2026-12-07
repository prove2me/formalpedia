-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelbergEulerProduct.local_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:44:57.732712+00:00
-- url     : https://prove2.me/submissions/da7a8171-438f-4676-9eaa-51d969e87876

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_ca.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergEulerProductPartial
import Theorems.hex_7a.hex_97.Thm_GlobalTheory_CompanionTheory_RankinSelbergEulerProduct_finprod_split
import Theorems.hex_96.hex_85.Thm_GlobalTheory_CompanionTheory_RankinSelbergEulerProduct_finAt_diag
import Theorems.hex_ac.hex_d8.Thm_GlobalTheory_CompanionTheory_RankinSelbergEulerProduct_lc_symm
import Theorems.hex_ca.hex_bb.Thm_GlobalTheory_CompanionTheory_RankinSelbergEulerProduct_mulSupport_char_finite
import Theorems.hex_f6.hex_af.Thm_GlobalTheory_CompanionTheory_RankinSelbergEulerProduct_mulSupport_mp_finite
import Theorems.hex_fa.hex_4b.Thm_GlobalTheory_CompanionTheory_RankinSelbergEulerProduct_w_inv
import Theorems.hex_53.hex_b5.Thm_GlobalTheory_CompanionTheory_RankinSelbergEulerProduct_mulSupport_w_finite
import Theorems.hex_35.hex_8f.Thm_GroundTheory_Automorphic_Reduction_finAt_mul
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergEulerProduct
variable {N : ℕ} {ω : HeckeCharacter ℚ} {W : G2 → ℂ} {μ₁ μ₂ : ∀ v : Pl, (Qv v)ˣ →* ℂˣ}
  {φ₀ : ∀ v : Pl, (Fin 2 → Qv v) → ℂ}
namespace GlobalTheory.CompanionTheory.RankinSelbergEulerProduct
theorem _root_.solution (hB : B0) (hM : M0) (hm : Mod N ω W μ₁ μ₂ φ₀) {S : Finset Pl}
    (hS : ∀ v, pOf v ∣ N → v ∈ S) (c : HeckeCharacter ℚ) {x : ∀ v : S, Qv v.1} {h : G2} (hxh : IsUn S x h)
    (s : ℂ) {κ : G2} (hκ : ∀ v, finAt v κ ∈ integralGL (Qv v) 2) (a : (InfiniteAdeleRing ℚ)ˣ) (b : Afˣ)
    {g : G2} (hg : g = dg2 ((IdeleGroup.prodEquiv ℚ).symm (a, b)) 1 * κ) :
    (∏ᶠ v : Pl, W2 (localAdelicChar ℚ v) (μ₁ v) (μ₂ v) (φ₀ v) (finAt v g)) *
      conj (∏ᶠ v : Pl, W2 (localAdelicChar ℚ v) (μ₁ v) (μ₂ v) (φ₀ v) (finAt v (g * h))) *
      (∏ᶠ v : Pl, ((localChar c v (lf v b) : ℂˣ) : ℂ)) * (∏ᶠ v : Pl, mp (lf v b) (s - 1)) =
    (∏ v : S, Aloc μ₁ μ₂ φ₀ c s S x κ v (lf v.1 b)) * ∏ᶠ v : {v : Pl // v ∉ S}, Gloc μ₁ μ₂ c s v.1 (lf v.1 b) := by
  have f1 := mulSupport_w_finite hB hM hm hS g
  have f2 := mulSupport_w_finite hB hM hm hS (g * h)
  have f3 := mulSupport_char_finite c b
  have f4 := mulSupport_mp_finite b (s - 1)
  have f2' : (Function.mulSupport fun v : Pl => conj (W2 (localAdelicChar ℚ v) (μ₁ v) (μ₂ v) (φ₀ v) (finAt v (g * h)))).Finite := by
    refine f2.subset fun v hv hc => hv ?_
    change conj _ = (1 : ℂ)
    rw [show W2 (localAdelicChar ℚ v) (μ₁ v) (μ₂ v) (φ₀ v) (finAt v (g * h)) = 1 from hc, map_one]
  have f12 := (f1.union f2').subset (Function.mulSupport_mul _ _)
  have f123 := (f12.union f3).subset (Function.mulSupport_mul _ _)
  have f1234 := (f123.union f4).subset (Function.mulSupport_mul _ _)
  rw [map_finprod (starRingEnd ℂ) f2, ← finprod_mul_distrib f1 f2', ← finprod_mul_distrib f12 f3,
    ← finprod_mul_distrib f123 f4, finprod_split _ S f1234]
  have hfin : ∀ v, finAt v g = dg2 (lf v b) 1 * finAt v κ := fun v => by
    rw [hg, GroundTheory.Automorphic.Reduction.finAt_mul, finAt_diag, lc_symm]
  congr 1
  · refine Finset.prod_congr rfl fun v _ => ?_
    rw [Aloc, GroundTheory.Automorphic.Reduction.finAt_mul, hfin, hxh.1 v]
  · refine finprod_congr fun v => ?_
    have hv : ¬ pOf v.1 ∣ N := fun h' => v.2 (hS _ h')
    rw [Gloc, GroundTheory.Automorphic.Reduction.finAt_mul, hxh.2.1 v.1 v.2, mul_one, hfin,
      w_inv hB hM hm hv (hκ v.1), (hm.good v.1 hv).2.2]
end GlobalTheory.CompanionTheory.RankinSelbergEulerProduct
