-- Prove2me | solution 1 for GlobalTheory.isUUOver_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:59:57.65214+00:00
-- url     : https://prove2.me/submissions/67d1eb8b-6833-414c-951c-b8f25f03be6d

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_e9.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalSymLiftExistsUniqueGlobalStatement
import Definitions.hex_81.hex_16.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsTranslationSectionsUniversalObject
import Definitions.hex_78.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalSymLiftMulOddStatement
import Definitions.hex_a3.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ThetaGrpActsLinearly
import Definitions.hex_cb.hex_04.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaGroupShiftHalfTorsionRoot
import Theorems.hex_54.hex_02.Thm_GlobalTheory_RootShift_exists_isActOf
import Theorems.hex_49.hex_7a.Thm_GlobalTheory_RootShift_act_smul
import Theorems.hex_aa.hex_35.Thm_GlobalTheory_RootShift_liftFun_one
import Theorems.hex_4e.hex_5e.Thm_P2M_GlobalTheory_RootShift_to__bijective_743932c42364
import Theorems.hex_1f.hex_fd.Thm_GlobalTheory_T_universal_symLift_exists_unique_global
import Theorems.hex_d1.hex_cb.Thm_GlobalTheory_T_universal_symLift_mul_odd
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_72.hex_5c.Thm_GlobalTheory_exists_isVtOver_and_existsUnique_isUUOver
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open RootShift
namespace GlobalTheory
theorem _root_.solution : Laws → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (B : Type) [CommRing B] (x0 : Sp B ⟶ Xo.X) (N : ℕ), Odd N → ∀ (s : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L 1 (ptO Xo x0))) (t u z : ptO Xo x0 ⟶ Xo.univ.t.G) (e : Γ((ptO Xo x0).left, ⊤)ˣ), t ^ (N ^ 2) = 1 → u ^ (N ^ 2) = 1 → z ^ (N ^ 2) = 1 → WeilIs Xo.univ.t.G Xo.univ.t.PP.L ((N : ℤ) ^ 2) t u 1 → WeilIs Xo.univ.t.G Xo.univ.t.PP.L ((N : ℤ) ^ 2) u z e → ∀ F F', IsUUOver Xo.univ.t.G Xo.univ.t.PP N s z (t * u) F → IsUUOver Xo.univ.t.G Xo.univ.t.PP N s (u * z) t F' → ∃ r : B, (toΓ B r) ^ 2 = (e : Γ((ptO Xo x0).left, ⊤)) ∧ r ^ (N ^ 2) = 1 ∧ ∀ j, F.f j = liftFun Xo.univ.t.G _ (T := ptO Xo x0) (toΓ B r) * F'.f j := by
  intro hLaw E _ _ _ H Dw l Xo B _ x0 N hN s t u z e ht hu hz wtu wuz F F' hF hF'
  have hL := Xo.univ.t.PP.isLB
  have htu : (t * u) ^ (N ^ 2) = 1 := by rw [mul_pow, ht, hu, _root_.one_mul]
  obtain ⟨α₀, α, s₁, s₂, Uuz, Ut, g₀, n₀, cα, tw, hUuz, a₁, hUt, a₂⟩ := hF'
  obtain ⟨Uz, Utu, hUz, hUtu⟩ : ∃ Uz Utu,
      SymLift Xo.univ.t.G Xo.univ.t.PP.L ((N : ℤ) ^ 2) (N ^ 2) z Uz ∧
      SymLift Xo.univ.t.G Xo.univ.t.PP.L ((N : ℤ) ^ 2) (N ^ 2) (t * u) Utu := by
    obtain ⟨-, -, -, -, Uz, Utu, -, -, -, -, h₁, -, h₂, -⟩ := hF
    exact ⟨Uz, Utu, h₁, h₂⟩
  obtain ⟨⟨Uu, hUu⟩, -⟩ := GlobalTheory.T.universal_symLift_exists_unique_global hLaw E H Dw l Xo N hN _ u hu
  obtain ⟨p, hp⟩ := exists_isActOf hL Uz s₁
  obtain ⟨q, hq⟩ := exists_isActOf hL Uu p
  obtain ⟨w, hw⟩ := exists_isActOf hL Ut q
  obtain ⟨G, hG⟩ := exists_isActOf hL Utu p
  obtain rfl : G = F :=
    ((exists_isVtOver_and_existsUnique_isUUOver hLaw E H Dw l Xo N hN _ s).2 z (t * u) hz htu).unique
      ⟨α₀, α, s₁, p, Uz, Utu, g₀, n₀, cα, tw, hUz, hp, hUtu, hG⟩ hF
  obtain ⟨r₀, r₀2, r₀N, h₀⟩ := GlobalTheory.T.universal_symLift_mul_odd hLaw E H Dw l Xo N hN _ t u Ut Uu Utu 1 hUt hUu hUtu wtu
  obtain ⟨r, r2, rN, h₁⟩ := GlobalTheory.T.universal_symLift_mul_odd hLaw E H Dw l Xo N hN _ u z Uu Uz Uuz e hUu hUz hUuz wuz
  obtain rfl : r₀ = 1 := by
    obtain ⟨m, hm⟩ : Odd (N ^ 2) := hN.pow
    rwa [hm, pow_succ, pow_mul, r₀2, one_pow, _root_.one_mul] at r₀N
  obtain ⟨ρ, hρ⟩ := (toΓ_bijective B).2 (r : Γ((ptO Xo x0).left, ⊤))
  refine ⟨ρ, ?_, (toΓ_bijective B).1 ?_, fun j => ?_⟩
  · rw [hρ]
    exact congrArg Units.val r2
  · rw [map_pow, map_one, hρ]
    exact congrArg Units.val rN
  · have e₀ := h₀ p q w G hq hw hG j
    rw [Units.val_one, liftFun_one, _root_.one_mul] at e₀
    rw [hρ, ← e₀]
    exact act_smul hL Ut _ (h₁ s₁ p q s₂ hp hq a₁) a₂ hw j
end GlobalTheory
