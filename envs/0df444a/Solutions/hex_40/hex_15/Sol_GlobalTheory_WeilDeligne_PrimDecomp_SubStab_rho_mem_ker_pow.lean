-- Prove2me | solution 1 for GlobalTheory.WeilDeligne.PrimDecomp.SubStab.rho_mem_ker_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:23:36.234279+00:00
-- url     : https://prove2.me/submissions/6ed3dc28-8bfa-45d8-bf7a-93e608f27d3d

import Mathlib
import Definitions.hex_62.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictHomApply
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_c7.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightFiltrationStrandDecomposition
import Theorems.hex_fc.hex_ed.Thm_GlobalTheory_WeilDeligne_PrimDecomp_SubStab_rho_pow_N_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.PrimDecomp GlobalTheory.LocLanglands
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.PrimDecomp GlobalTheory.WeilDeligne.PrimDecomp.SubStab
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
namespace GlobalTheory.WeilDeligne.PrimDecomp.SubStab
theorem _root_.solution (a : WDRep h V) (σ : Weil h) (j : ℕ) (v : V) (hv : (a.N ^ j) v = 0) :
    (a.N ^ j) (a.ρ σ v) = 0 := by
  have h1 := rho_pow_N_apply a σ⁻¹ j (a.ρ σ v)
  have h2 : a.ρ σ⁻¹ (a.ρ σ v) = v := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  rw [h2, hv, smul_zero] at h1
  have h3 : a.ρ σ (a.ρ σ⁻¹ ((a.N ^ j) (a.ρ σ v))) = (a.N ^ j) (a.ρ σ v) := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  rw [← h3, h1, map_zero]
end GlobalTheory.WeilDeligne.PrimDecomp.SubStab
