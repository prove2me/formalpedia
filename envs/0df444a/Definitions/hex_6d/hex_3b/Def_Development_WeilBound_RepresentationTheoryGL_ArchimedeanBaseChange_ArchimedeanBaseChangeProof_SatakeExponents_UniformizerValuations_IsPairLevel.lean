-- Prove2me | Definitions.hex_6d.hex_3b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_IsPairLevel
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_IsPairLevel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T18:47:02.336955+00:00
-- url     : https://prove2.me/theorems/6d3b2e45-848b-50c0-b19a-7b9478103972
-- title:
--   Is Pair Level
-- statement:
--   Definitions and structural lemmas for Is Pair Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/IsPairLevel.lean

import Definitions.hex_05.hex_61.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameL
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_a3.hex_17.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_blk
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_9f.hex_89.Thm_Formalism_FourierDecayAlt_P_Ux11_loc
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_b2.hex_db.Thm_GlobalTheory_Core_Rk_MITower_ker
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_ThetaAlgebraic_Gen_prod
import Theorems.hex_a0.hex_33.Thm_GlobalTheory_ThetaConj_ProdLin_Rel_prod
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.LFun
open PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcN.F2 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.Bc.ArchbcB.B
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.Rg.BcB.F.Ex0
def SecEx : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (S₀ : Finset (Pl E)), S₀.card ≤ 1 →
  ∃ Sec : Set (Pl E), IsSection Sec ∧ (∀ w ∈ S₀, w ∈ Sec) ∧ ∀ w, ¬ IsSplitAt w → w ∈ Sec
def MuEx : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], GlobalTheory.BCT.Unr E →
  ∃ (μ : HChar E) (e : InfinitePlace E → ℤ), IsMu μ e ∧ (∀ w : Pl E, ¬ IsSplitAt w → μ.UnrAt w) ∧ (∀ᶠ w : Pl E in cofinite, μ.UnrAt w) ∧
    ∀ w : Pl E, IsOpen ((μ.loc w).ker : Set (w.adicCompletion E)ˣ)
def UnifEx : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], GlobalTheory.BCT.Unr E → ∀ w : Pl E,
  ∃ ϖ : (w.adicCompletion E)ˣ, IsUnifAt ϖ ∧ IsUnifV E w (ϖ : w.adicCompletion E)
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
def IsPairLevel {a b : ℕ} {w : Pl E} (L : Subgroup (GLw a w × GLw b w)) : Prop :=
  ∃ L₁ L₂, L = Subgroup.prod L₁ L₂ ∧ GlobalTheory.BCT.IsLevel (thL a w) (KGL w a) L₁ ∧ GlobalTheory.BCT.IsLevel (thL b w) (KGL w b) L₂
def BadEx : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], GlobalTheory.BCT.Unr E → ∀ (n a : ℕ), a ≤ n → ∀ (w : Pl E)
  (μ : (w.adicCompletion E)ˣ →* ℂˣ), IsOpen (μ.ker : Set (w.adicCompletion E)ˣ) → ∀ m : ℕ, 1 ≤ m → ∀ KB : Subgroup (UL n w), IsCong m KB →
    ∃ (L : Subgroup (GLw a w × GLw (n - a) w)) (φ : LF a (n - a) w), IsPairLevel L ∧ IsHecke L φ ∧
      Match n a (n - a) w μ (U.lone KB) φ
def SplitEx : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (w : Pl E), IsSplitAt w →
  ∀ μ : (w.adicCompletion E)ˣ →* ℂˣ, IsOpen (μ.ker : Set (w.adicCompletion E)ˣ) → ∀ m : ℕ, 1 ≤ m → ∀ KB : Subgroup (UL n w), IsCong m KB →
    ∃ (K' : Subgroup (GLw n w)) (X : Finset (GLw n w)) (e : GLw n w → ℂ) (L : ∀ a : ℕ, Subgroup (GLw a w × GLw (n - a) w)),
      K'.subgroupOf (UL n w) = KB ∧ IsOpen (K' : Set (GLw n w)) ∧ K' ≤ KGL w n ∧
      (∀ k ∈ KGL w n, ∀ k' ∈ K', k * k' * k⁻¹ ∈ K') ∧ (∀ x ∈ X, x ∈ KGL w n) ∧ (∀ k ∈ KGL w n, ∃! x ∈ X, x⁻¹ * k ∈ K') ∧
      IsHk K' e ∧ ∀ a (ha : a ≤ n), IsPairLevel (L a) ∧ ∀ y ∈ L a, y ∈ leviOf (Nat.add_sub_of_le ha) w K' ∧
        μ (GeneralLinearGroup.det y.1 ^ (n - a) * GeneralLinearGroup.det y.2 ^ a) = 1
def KEx : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (Sec : Set (Pl E)), IsSection Sec →
  ∀ R : Finset (Pl E), (∀ w ∈ R, w ∈ Sec) → ∀ μ : ∀ w : Pl E, (w.adicCompletion E)ˣ →* ℂˣ,
  (∀ w, IsOpen ((μ w).ker : Set (w.adicCompletion E)ˣ)) → ∀ L : ∀ (a : ℕ) (w : Pl E), Subgroup (GLw a w × GLw (n - a) w),
  (∀ a ≤ n, ∀ w ∈ R, IsPairLevel (L a w)) →
    ∃ K : ∀ w : Pl E, Subgroup (GLw n w), F5.IsLevel K ∧ (∀ w, IsCompact (K w : Set (GLw n w))) ∧
      (∀ w : Pl E, (∀ u ∈ R, u.under (𝓞 (maximalRealSubfield E)) ≠ w.under (𝓞 (maximalRealSubfield E))) → K w = KGL w n) ∧
      (∀ a (ha : a ≤ n), ∀ w ∈ R, ∀ m X, blk (Nat.add_sub_of_le ha) w m X ∈ K w →
        m ∈ L a w ∧ μ w (GeneralLinearGroup.det m.1 ^ (n - a) * GeneralLinearGroup.det m.2 ^ a) = 1) ∧
      ∀ a (ha : a ≤ n), ∀ w ∈ R, IsSplitAt w → ∀ u, ConjPl w u → ∀ m X, blk (Nat.add_sub_of_le ha) u m X ∈ K u →
        μ u (GeneralLinearGroup.det m.1 ^ (n - a) * GeneralLinearGroup.det m.2 ^ a) = 1 ∧
          ∃ m' ∈ L a w, embW a u m.1 = embT a w m'.1 ∧ embW (n - a) u m.2 = embT (n - a) w m'.2
end PositivityTheory.Rg.BcB.F.Ex0
end


