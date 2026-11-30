-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.apx_L
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:27:26.311432+00:00
-- url     : https://prove2.me/submissions/25c03b06-5482-490d-bc2d-71fa7526a4d8

import Definitions.hex_b4.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinSStab
import Definitions.hex_31.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinSAbs
import Definitions.hex_c9.hex_8b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinSApx
import Definitions.hex_0a.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinSClsD
import Theorems.hex_65.hex_f9.Thm_UpperTheory_V_Z_Sym_Glob_apx
import Theorems.hex_05.hex_0f.Thm_UpperTheory_V_Z_Sym_Glob_exists_nat_mul
import Theorems.hex_d2.hex_4c.Thm_UpperTheory_V_Z_Sym_Glob_isIntegral_Ov
import Theorems.hex_e6.hex_a4.Thm_UpperTheory_V_Z_Sym_Glob_isIntegral_coords
import Theorems.hex_1e.hex_7d.Thm_UpperTheory_V_Z_Sym_Glob_isIntegral_glob
import Theorems.hex_f1.hex_d2.Thm_UpperTheory_V_Z_Sym_Glob_isIntegral_of_coords

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace UpperTheory.V.Z.Sym.Glob
open NumberField IsDedekindDomain Matrix Loc
variable {F : Type} [Field F] [NumberField F] {Δ : F}
private theorem apx_alg {K K' O : Type} [Field K] [Field K'] [CommRing O] [Algebra O K'] (f : K →+* K') (Δ : K) (a : Lsq K' (f Δ))
    (n m : ℕ) (x1 x2 : K) (h : f ((n : K) * m) ≠ 0) (hm : IsIntegral O (f ((m : K) * Δ)))
    (h1 : IsIntegral O ((f ((n : K) * m))⁻¹ * a.re - f x1)) (h2 : IsIntegral O ((f ((n : K) * m))⁻¹ * a.im - f x2)) :
    ∃ r : Lsq K' (f Δ), IsIntegral O r ∧ a = lmap f Δ ⟨n * m * x1, n * m * x2⟩ + n * r := by
  simp only [map_mul, map_natCast] at h hm h1 h2
  refine ⟨_, isIntegral_of_coords (a := ⟨((n : K') * m)⁻¹ * a.re - f x1, ((n : K') * m)⁻¹ * a.im - f x2⟩)
    (isIntegral_natCast m) hm h1 h2, ?_⟩
  have hn := left_ne_zero_of_mul h
  have hm' := right_ne_zero_of_mul h
  ext <;> simp [lmap] <;> field_simp <;> ring
private theorem apx_den {K K' O : Type} [Field K] [Field K'] [CommRing O] [Algebra O K'] (f : K →+* K') (Δ : K) (a : Lsq K' (f Δ))
    (ha : IsIntegral O a) (m : ℕ) (c : K) (h : f c ≠ 0) (hm : IsIntegral O (f ((m : K) * Δ))) :
    IsIntegral O (f (2 * m * Δ * c) * ((f c)⁻¹ * a.re)) ∧ IsIntegral O (f (2 * m * Δ * c) * ((f c)⁻¹ * a.im)) := by
  simp only [map_mul, map_natCast, map_ofNat, mul_assoc _ (f c), mul_inv_cancel_left₀ h] at hm ⊢
  exact isIntegral_coords ha (isIntegral_natCast m) hm
end UpperTheory.V.Z.Sym.Glob
end
end

set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob
open NumberField IsDedekindDomain Matrix Loc
variable {F : Type} [Field F] [NumberField F] {Δ : F}
namespace UpperTheory.V.Z.Sym.Glob
theorem _root_.solution (hΔ : Δ ≠ 0) (a : ∀ v : Pl F, Lsq (Kv v) (cv v Δ)) (ha : ∀ v, IsIntegral (Ov v) (a v)) (n : ℕ) (hn : n ≠ 0) :
    ∃ (x : Lsq F Δ) (r : ∀ v : Pl F, Lsq (Kv v) (cv v Δ)), ∀ v, IsIntegral (Ov v) (r v) ∧ a v = lmap (cv v) Δ x + n * r v := by
  obtain ⟨m, hm0, hm⟩ := exists_nat_mul Δ
  have hc : (2 * m * Δ * (n * m) : F) ≠ 0 := by simp [hΔ, hm0, hn]
  have hmv := isIntegral_glob.1 hm
  have hnm : ∀ v : Pl F, cv v ((n : F) * m) ≠ 0 := fun v => (_root_.map_ne_zero _).2 (by simp [hm0, hn])
  have hi := fun v => apx_den (cv v) Δ (a v) (ha v) m _ (hnm v) (hmv v)
  obtain ⟨x1, h1⟩ := apx _ hc _ fun v => isIntegral_Ov.1 (hi v).1
  obtain ⟨x2, h2⟩ := apx _ hc _ fun v => isIntegral_Ov.1 (hi v).2
  choose r hr using fun v => apx_alg (O := Ov v) (cv v) Δ (a v) n m x1 x2 (hnm v) (hmv v) (isIntegral_Ov.2 (h1 v))
    (isIntegral_Ov.2 (h2 v))
  exact ⟨_, r, hr⟩
end UpperTheory.V.Z.Sym.Glob
