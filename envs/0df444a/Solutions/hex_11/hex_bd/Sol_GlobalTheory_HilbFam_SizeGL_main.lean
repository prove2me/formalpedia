-- Prove2me | solution 1 for GlobalTheory.HilbFam.SizeGL.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:21:57.795677+00:00
-- url     : https://prove2.me/submissions/0694a040-cfa0-4459-9240-be40eb147e77

import Mathlib
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasLevelStd
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_41.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertEisensteinCoefficientValuationBoundStatement
import Definitions.hex_ce.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHilbertLatticeContainsAndCoordinateSizeStatement
import Definitions.hex_cc.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertLatticeTwistHasLevel
import Definitions.hex_dd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModularGroupRowVecAndConjRightActions
import Definitions.hex_d8.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeierstrassTorsionQExpansionIntegralStatement
import Definitions.hex_94.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicValuationAtLeastAtEmbeddingRingOps
import Definitions.hex_42.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsSideTer
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_e7.hex_44.Thm_GlobalTheory_AllClasses_IsIsometryTower_twist
import Theorems.hex_a6.hex_f6.Thm_GlobalTheory_AllClasses_Occurs_twist
import Theorems.hex_20.hex_58.Thm_GlobalTheory_BiextTriv_IsNormGen_twist
import Theorems.hex_dd.hex_8f.Thm_GlobalTheory_EvenTriv_Compat_twist
import Theorems.hex_27.hex_84.Thm_GlobalTheory_HilbFam_hasLevel_twist_of_hasLevel
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_7f.hex_c1.Thm_GlobalTheory_QFam_SzSum_sz_ring
import Theorems.hex_da.hex_6c.Thm_GlobalTheory_T_hilbertEisenstein_coefficient_valuation_bound
import Theorems.hex_3b.hex_d1.Thm_GlobalTheory_T_twistedHilbertLattice_contains_and_coordinate_size
import Theorems.hex_20.hex_d3.Thm_GlobalTheory_T_weierstrassTorsion_qExpansion_integral
import Theorems.hex_2c.hex_ac.Thm_GlobalTheory_VB_IsVB_twist
import Theorems.hex_5b.hex_cc.Thm_GlobalTheory_WpFam_Act_rightActions
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField UpperHalfPlane GlobalTheory.HilbFam GlobalTheory.QFam
open GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization (Emb Frac latM qPow upperHalf cK omegaFactor IsPartialZeta HasExpansion)
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (iterD partialD)
open scoped Classical MatrixGroups nonZeroDivisors
open GlobalTheory.LatVal (Sz)
open GlobalTheory.LatJet (EisExp IsEis FR)
open GlobalTheory.WpFam
open GlobalTheory GlobalTheory.HilbFam GlobalTheory.HilbFam.SizeGL
namespace GlobalTheory.HilbFam.SizeGL
theorem _root_.solution : EisExp → ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F], 2 ≤ Module.finrank ℚ F → ∀ (s N : ℕ) [NeZero N] (L : Lat F), 1 ≤ s → HasLevel N L → ∀ [IsGalois ℚ F] (z : ClassGroup (𝓞 F) → ℚ), ZetaVals (2 * s) z → ∀ (l : ℕ) [Fact l.Prime] (lam : algebraicClosure ℚ ℂ →+* ℂ_[l]) (κ : Emb F → ℕ) (y : Fin 2 → ZMod N) (M M' b : ℕ) (e ρ₀ ρ : ℝ), 0 ≤ e → (∀ C, -(padicValRat l (z C / 2 ^ Module.finrank ℚ F) : ℝ) ≤ e) → ¬ l ∣ M → (∀ x ∈ stdLat F, ((M * l ^ b : ℕ) : 𝓞 F) • x ∈ L) → (∀ v ∈ L, ∀ (j : Fin 2) (i : Emb F), Sz l lam ρ₀ ((i (v j) : ℝ) : ℂ)) → Sz l lam ρ₀ (N : ℂ) → b + (padicValInt l (discr F) : ℝ) / Module.finrank ℚ F + ρ₀ ≤ ρ → 0 ≤ ρ → ¬ l ∣ M' → M' • y = 0 → y ≠ 0 → ∀ α : GL (Fin 2) (ZMod N), QAll (Sz l lam (e + s * (padicValInt l (discr F) : ℝ) + 2 * s * b * Module.finrank ℚ F + (∑ i, κ i : ℕ) * ρ)) N (hfun (2 * s) (twist N L ((α : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N))) κ (wB N (vmul y (α)))) := by
  intro hE F _ _ _ hf s N _ L hs hL _ z hz l _ lam κ y M M' b e ρ₀ ρ he hze hlM hML hLsz hNsz hρ hρ0 hlM' hMy hy α
  have hA := GlobalTheory.WpFam.Act.rightActions N
  have hS := GlobalTheory.QFam.SzSum.sz_ring l lam
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hTw : HasLevel N (twist N L ((α : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N))) :=
    GlobalTheory.HilbFam.hasLevel_twist_of_hasLevel F N L _ hL
  obtain ⟨hmem, hsz⟩ := GlobalTheory.T.twistedHilbertLattice_contains_and_coordinate_size l lam F N (M * l ^ b) L α ρ₀ hL.2 hML hLsz hNsz
  have hx : M' • vmul y α = 0 := by rw [← hA.2.2.2.2.2.1, hMy]; exact (hA.2.2.2.2.1 0 α).mpr rfl
  have hx0 : vmul y α ≠ 0 := fun h => hy ((hA.2.2.2.2.1 y α).mp h)
  obtain ⟨hQ, -⟩ := GlobalTheory.T.weierstrassTorsion_qExpansion_integral l lam N M' (vmul y α) hlM' hx hx0
  have hQρ : QAll (Sz l lam ρ) N (wB N (vmul y α)) := by
    obtain ⟨a, ha, hp⟩ := hQ
    exact ⟨a, ha, fun n => hS.2.2.2.1 0 ρ _ hρ0 (hp n)⟩
  exact GlobalTheory.T.hilbertEisenstein_coefficient_valuation_bound hE F hf s N _ hs hN hTw z hz l lam κ (wB N (vmul y α)) M b e ρ₀ ρ he hze hlM hmem hsz hρ hQρ
end GlobalTheory.HilbFam.SizeGL
