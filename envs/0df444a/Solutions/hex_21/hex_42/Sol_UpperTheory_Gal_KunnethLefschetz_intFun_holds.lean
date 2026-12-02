-- Prove2me | solution 1 for UpperTheory.Gal.KunnethLefschetz.intFun_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T10:40:37.007171+00:00
-- url     : https://prove2.me/submissions/7cea6aec-f429-46ce-b814-8faed8d1f4db

import Definitions.hex_e9.hex_d8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_ProjectiveBaseChange_AdicTopOf
import Definitions.hex_e3.hex_5f.Def_Development_EtaleCohomology_EtaleTrace_H0LimitCoherence
import Definitions.hex_4d.hex_7c.Def_Development_EtaleCohomology_EtaleTrace_LRingPf
import Definitions.hex_1d.hex_b6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_ProjectiveBaseChange_PIntFun
import Theorems.hex_b5.hex_f8.Thm_LateralTheory_EtaleTrace_H0LimitCoherence_tensor_form
import Theorems.hex_f3.hex_96.Thm_LateralTheory_EtaleTrace_LRingPf_cupL_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.EtaleTrace CrystallineSemistableComparison ReciprocityTheory.ChartRestriction.G.Geo.Tor UpperTheory.Gal.KunnethLefschetz
open scoped TensorProduct DirectSum
namespace UpperTheory.Gal.KunnethLefschetz
theorem _root_.solution :
    UpperTheory.Gal.KunnethLefschetz.IntFun := by
  intro hB l _ K M hR i j r g h hspan
  refine eq_top_iff.mpr (le_trans (le_of_eq hspan.symm) ?_)
  apply Submodule.span_le.mpr
  rintro f ⟨s, y, hy⟩
  obtain ⟨b, y0, hb, rfl⟩ := LateralTheory.EtaleTrace.H0LimitCoherence.tensor_form l y
  have hb' : ((b : ℚ_[l])) ≠ 0 := fun e => hb (PadicInt.coe_eq_zero.mp e)
  have hone : (1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] y0 = (b : ℚ_[l]) • (((b : ℚ_[l]))⁻¹ ⊗ₜ[ℤ_[l]] y0) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_inv_cancel₀ hb']
  have hmem : ((b : ℚ_[l]) • f) ∈
      {f | ∃ s y, ∀ (x : M.T i), ∃ z, M.CupT x y z ∧ M.toV (i + j) z = f (M.toV i x) • g s} := by
    refine ⟨s, y0, fun x => ⟨LateralTheory.EtaleTrace.LRingPf.cupL l M.spc h hB x y0, ?_, ?_⟩⟩
    · intro k
      exact LateralTheory.EtaleTrace.LRingPf.cupL_apply l M.spc h hB x y0 k
    · have hc := hR.isCup (GlobalTheory.Et.geom (PadicAlgCl l) M.q) (i : ℤ) (j : ℤ) ((i + j : ℕ) : ℤ) h x y0
        (LateralTheory.EtaleTrace.LRingPf.cupL l M.spc h hB x y0)
        (fun k => LateralTheory.EtaleTrace.LRingPf.cupL_apply l M.spc h hB x y0 k)
      have hx := hy (1 ⊗ₜ[ℤ_[l]] x)
      change (1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] (LateralTheory.EtaleTrace.LRingPf.cupL l M.spc h hB x y0) = _
      rw [← hc, hone, LinearMap.map_smul, hx, smul_smul]
      rfl
  have hsub := Submodule.subset_span (R := ℚ_[l]) hmem
  have hsm := Submodule.smul_mem _ ((b : ℚ_[l]))⁻¹ hsub
  rw [smul_smul, inv_mul_cancel₀ hb', one_smul] at hsm
  exact hsm
end UpperTheory.Gal.KunnethLefschetz
