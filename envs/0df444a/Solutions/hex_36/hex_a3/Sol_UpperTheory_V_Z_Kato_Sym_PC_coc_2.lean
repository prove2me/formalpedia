-- Prove2me | solution 2 for UpperTheory.V.Z.Kato.Sym.PC.coc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:49:30.219807+00:00
-- url     : https://prove2.me/submissions/036e355e-748d-4353-9d73-40875fda1f78

import Definitions.hex_ff.hex_df.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_SymExOf
import Definitions.hex_c7.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_ExistsAlgebraicClosureLift
import Definitions.hex_6d.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_MvComp
import Definitions.hex_03.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_MvEx
import Definitions.hex_52.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_SiegelAdmissibleToRat
import Definitions.hex_aa.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_CycSpecAlt
import Definitions.hex_4e.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_ExponentialInjectivity_Imports
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_50.hex_c0.Thm_GlobalTheory_K4_gal_mul_apply
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9c.hex_95.Thm_UpperTheory_V_Z_Kato_Sym_admB
import Theorems.hex_28.hex_35.Thm_UpperTheory_V_Z_Kato_Sym_mvComp
import Theorems.hex_99.hex_d1.Thm_UpperTheory_V_Z_Kato_Sym_mvEx
import Theorems.hex_43.hex_73.Thm_UpperTheory_V_Z_Kato_Sym_rowB
import Theorems.hex_57.hex_b9.Thm_UpperTheory_V_Z_Kato_Sym_sgB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.V.Z.Kato.Sym
namespace UpperTheory.V.Z.Kato.Sym.PC
theorem _root_.solution :
    ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (m c d M : ℕ), 0 < m → 1 < c → 1 < d → Nat.Coprime c 6 → Nat.Coprime d 6 → Lv c d M → ∀ t w, IsSec X m t → IsSymb X m c d M t w → ∀ s s' x y, Ok x y → Cgr m (w (s * s') x y) (w s x y * tw X m M s (w s') x y) := by
  intro Ω _ _ _ ε X m c d M hm hc hd hc6 hd6 hL t w ht hw s s' x y hxy
  unfold Lv at hL
  unfold IsSec at ht
  unfold IsSymb at hw
  obtain ⟨hM, hcM, hdM⟩ := hL
  obtain ⟨hgr, hok, -⟩ := rowB Ω M hM
  obtain ⟨-, hadm, -⟩ := admB Ω ε X
  set x1 := gr M s⁻¹ x
  set y1 := gr M s⁻¹ y
  have hxy1 : Ok x1 y1 := (hok x y hxy).2.2.1 s⁻¹
  have hxy2 : Ok (gr M s'⁻¹ x1) (gr M s'⁻¹ y1) := (hok x1 y1 hxy1).2.2.1 s'⁻¹
  have ex : gr M (s * s')⁻¹ x = gr M s'⁻¹ x1 := by rw [mul_inv_rev, (hgr _ _ _).1]
  have ey : gr M (s * s')⁻¹ y = gr M s'⁻¹ y1 := by rw [mul_inv_rev, (hgr _ _ _).1]
  have w1 := (hw s' x1 y1 hxy1).2
  have w2 := (hw s x y hxy).2
  have w3 := (hw (s * s') x y hxy).2
  rw [ex, ey] at w3
  have pt : ∀ a b : Row M, Ok a b → IsPt X m (sg X c M a) (sg X d M b) (t (sg X c M a) (sg X d M b)) := by
    intro a b hab
    exact (ht _ _ (sgB Ω ε X c M hc hc6 hM hcM a (hok a b hab).1).1 (sgB Ω ε X d M hd hd6 hM hdM b (hok a b hab).2.1).1).1
  have gs : ∀ (r : Gal(Ω/ℚ)) (a b : Row M), Ok a b → (X.gal r) (sg X c M a) = sg X c M (gr M r a) ∧ (X.gal r) (sg X d M b) = sg X d M (gr M r b) := by
    intro r a b hab
    exact ⟨(sgB Ω ε X c M hc hc6 hM hcM a (hok a b hab).1).2.2.1 r, (sgB Ω ε X d M hd hd6 hM hdM b (hok a b hab).2.1).2.2.1 r⟩
  have inv1 : ∀ (r : Gal(Ω/ℚ)) (a : Row M), gr M r (gr M r⁻¹ a) = a := by
    intro r a
    rw [← (hgr _ _ _).1, mul_inv_cancel, (hgr 1 1 a).2]
  have q1 : IsPt X m ((X.gal s') (sg X c M (gr M s'⁻¹ x1))) ((X.gal s') (sg X d M (gr M s'⁻¹ y1))) (t (sg X c M x1) (sg X d M y1)) := by
    rw [(gs s' _ _ hxy2).1, (gs s' _ _ hxy2).2, inv1, inv1]
    exact pt _ _ hxy1
  have q2 : IsPt X m ((X.gal s) ((X.gal s') (sg X c M (gr M s'⁻¹ x1)))) ((X.gal s) ((X.gal s') (sg X d M (gr M s'⁻¹ y1)))) (t (sg X c M x) (sg X d M y)) := by
    rw [(gs s' _ _ hxy2).1, (gs s' _ _ hxy2).2, inv1, inv1, (gs s _ _ hxy1).1, (gs s _ _ hxy1).2, inv1, inv1]
    exact pt _ _ hxy
  have comp := mvComp Ω ε X m hm (X.gal s') (X.gal s) s' s (hadm s') (hadm s) _ _ _ _ _ (pt _ _ hxy2) q1 q2 _ _ w1 w2
  have eg : (X.gal s').trans (X.gal s) = X.gal (s * s') := by
    ext f
    rw [gal_mul_apply]
    rfl
  rw [eg] at comp
  have u := ((mvEx Ω ε X m hm (X.gal (s * s')) (s * s') (hadm _) _ _ _ (pt _ _ hxy2)).2.2.2 _ ?_ _ _ comp).1 w3
  · unfold tw
    rw [mul_comm (w s x y)]
    exact u
  · rw [gal_mul_apply, gal_mul_apply]
    exact q2
end UpperTheory.V.Z.Kato.Sym.PC
