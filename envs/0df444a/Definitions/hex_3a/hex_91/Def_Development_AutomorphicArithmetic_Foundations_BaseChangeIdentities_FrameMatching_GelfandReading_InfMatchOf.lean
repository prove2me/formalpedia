-- Prove2me | Definitions.hex_3a.hex_91.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_FrameMatching_GelfandReading_InfMatchOf
-- name    : Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_FrameMatching_GelfandReading_InfMatchOf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T18:40:36.768558+00:00
-- url     : https://prove2.me/theorems/3a91f0d0-6a0b-5ee6-9928-f3d1c4209d03
-- title:
--   Inf Match Of
-- statement:
--   Definitions and structural lemmas for Inf Match Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/BaseChangeIdentities/FrameMatching/GelfandReading/InfMatchOf.lean

import Definitions.hex_93.hex_0e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameA
import Definitions.hex_05.hex_61.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameL
import Definitions.hex_05.hex_8a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdjKer0
import Definitions.hex_b5.hex_06.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_DataExOf
import Definitions.hex_24.hex_5f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_ActHecke
import Definitions.hex_86.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_GammaZetaNablaCancel
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_69.hex_40.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_sum
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_33.hex_58.Thm_Formalism_FourierDecayAlt_P_ClosureOperators_gen
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_89.hex_15.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_sum
import Theorems.hex_bf.hex_c2.Thm_Formalism_FourierDecayAlt_P_G9_gen
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d0.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_sum
import Theorems.hex_86.hex_aa.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Good_sum
import Theorems.hex_3b.hex_68.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_sum
import Theorems.hex_18.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_sum
import Theorems.hex_5d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_sum
import Theorems.hex_ba.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sum
import Theorems.hex_b6.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sum
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_a3.hex_17.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_blk
import Theorems.hex_a9.hex_6b.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_gamma_zeta_nabla_cancel
import Theorems.hex_db.hex_b7.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_sum
import Theorems.hex_9b.hex_73.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_sum
import Theorems.hex_e8.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_sum
import Theorems.hex_11.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_sum
import Theorems.hex_ac.hex_cd.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_sum
import Theorems.hex_9f.hex_89.Thm_Formalism_FourierDecayAlt_P_Ux11_loc
import Theorems.hex_7b.hex_0a.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_sum
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_fe.hex_4f.Thm_Formalism_PairingDivisionLocalBalance_GeV_sum
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_AbLaw_SecBC_Rep_sum
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_0d.hex_2b.Thm_GlobalTheory_ProdThetaConj_ConjPair_sum
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_6a.hex_3b.Thm_GlobalTheory_ThetaAlgebraic_Gen_sum
import Theorems.hex_96.hex_df.Thm_GlobalTheory_ThetaAlgebraic_Good_sum
import Theorems.hex_48.hex_28.Thm_GlobalTheory_ThetaConj_CjF_sum
import Theorems.hex_0c.hex_63.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_sum
import Theorems.hex_c1.hex_3f.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_sum
import Theorems.hex_1f.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_OpBound_sum
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_91.hex_05.Thm_PI_UnitaryGroupMassFormula_PolyCoef_IsPD_sum
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open PositivityTheory.Rg.BcB.One PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.SpectralAccumulation
open PositivityTheory.Rg.BcN.F2 PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.BcB.F
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] PositivityTheory.Rg.BcB.F.borelG PositivityTheory.Rg.BcB.F.borelF PositivityTheory.Rg.BcB.F.borelA GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.BaseChangeIdentities.GelfandReading
def ChiOf : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (π : Submodule ℂ (UA E n → ℂ)) (S T : Finset (Pl E))
  (K : ∀ w : Pl E, Subgroup (GLw n w)) (W : ∀ N : ℕ, Submodule ℂ (Kinf E N → ℂ)) (G : GenIn π S T K W) (Q : Prop),
  G.c G.a₀ G.i₀ = 1 →
  (∀ (s : G.ι) (χ : Rd.ChAlg (fun x => G.g x s) (star ((G.β s).op ^ G.m) * (G.β s).op ^ G.m) →⋆ₐ[ℂ] ℂ),
    (∀ y, ‖χ y‖ ≤ ‖(y : (G.B s).Hb →L[ℂ] (G.B s).Hb)‖) →
    (∀ x, χ ⟨(G.g x s).op, StarAlgebra.subset_adjoin ℂ _ (Or.inl ⟨x, rfl⟩)⟩ = G.c x G.i₀) →
    χ ⟨star ((G.β s).op ^ G.m) * (G.β s).op ^ G.m, StarAlgebra.subset_adjoin ℂ _ (Or.inr rfl)⟩ ≠ 0 → Q) →
  GRead (H := G.H) G.gen G.βop G.m G.v Q
def PowNe : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (B : Block E) (t : PT B) (m : ℕ) (A : Type)
  (F : A × B.κ → H E B.a B.b → ℂ) (U U' : Subgroup (Hf E B.a B.b)), t.Ok → IsOpen (U : Set (Hf E B.a B.b)) →
  IsOpen (U' : Set (Hf E B.a B.b)) → (∀ i, ∀ u ∈ U, ∀ x, F i (x * finH u) = F i x) →
  (∀ x y, ∀ u ∈ U', ∀ h, t.ψ x y (u * h) = t.ψ x y h) →
  convF B.ν (mulF B.ν (t.adj'.pw m).ψ (t.pw m).ψ) F ≠ 0 → (convF B.ν t.ψ)^[m + 1] F ≠ 0
def PowNeOf : Prop := BlockOperatorsProductAdjoint → BlockWordOperators → Tail.ConvMul → PowNe
def InfMatch : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a : ℕ) (χ χ' : InfinitePlace E → Inf a),
  (∀ v s m, 1 ≤ m → 0 < a → GlobalTheory.Dec.gelfVal (χ v s) m = GlobalTheory.Dec.gelfVal (χ' v s) m) → mOf χ = mOf χ'
def InfMatchOf : Prop := gamma_zeta_nabla_cancel.GelfInj → InfMatch
def FmLev : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (κ : Pl E → Type) [∀ w, Fintype (κ w)] (S : Set (Pl E))
  (P : Finset (Pl E)) (B : Block E) (e : B.κ ≃ ∀ w : P, κ w) (L : LM κ B.a B.b), IsSection S → L.Ok P →
  ∃ U : Subgroup (Hf E B.a B.b), IsOpen (U : Set (Hf E B.a B.b)) ∧ ∀ x y, ∀ u ∈ U, ∀ h, fm S P B e L x y (u * h) = fm S P B e L x y h
def FmLevOf : Prop := FinConv → FmLev
def DerVal : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) (l₁ : InfinitePlace E → DomWeight a) (l₂ : InfinitePlace E → DomWeight b)
  (μ₁ : Measure (GA E a)) (μ₂ : Measure (GA E b)) (μa : Measure (PositivityTheory.RgTw.G a)) (μb : Measure (PositivityTheory.RgTw.G b))
  (A : Arch E a b l₁ l₂ μ₁ μ₂ μa μb) (κ : Type) [Fintype κ] (ψ ψ' : Matrix κ κ (Hf E a b → ℂ)) (r r' : ℝ) (v : InfinitePlace E)
  (s : Bool) (k : ℕ) (χa : InfinitePlace E → Inf a) (χb : InfinitePlace E → Inf b),
  (A.pt (fun v' => if v' = v then [(s, k)] else []) (fun _ => []) ψ r).val χa χb =
      GlobalTheory.Dec.gelfVal (χa v s) k * (A.pt (fun _ => []) (fun _ => []) ψ' r').val χa χb ∧
    (A.pt (fun _ => []) (fun v' => if v' = v then [(s, k)] else []) ψ r).val χa χb =
      GlobalTheory.Dec.gelfVal (χb v s) k * (A.pt (fun _ => []) (fun _ => []) ψ' r').val χa χb
def BetaInv : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (d : LocData E n), d.Ok → ∀ a (ha : a ≤ n), ∀ w ∈ d.P, ∀ x y,
  ∀ u ∈ d.lev a w, ∀ g, (d.betaL a ha).m w x y (u * g) = (d.betaL a ha).m w x y g ∧
    (d.betaL a ha).m w x y (g * u) = (d.betaL a ha).m w x y g
def BetaInvOf : Prop := (∀ (E : Type) [Field E] [NumberField E] [IsCMField E], LocOpUniformizer E) → BetaInv
def LocT : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (d : LocData E n), d.Ok → ∀ a (ha : a ≤ n) (μ : HChar E) (s₁ : Tr E a) (s₂ : Tr E (n - a))
  (Pa : Pre E a) (Pb : Pre E (n - a)) (D : Pre E n), Ctx μ s₁ s₂ Pa Pb D → ∀ w ∈ d.T, ∀ (m : ℕ) (G : d.kap w → H E a (n - a) → ℂ),
  1 ≤ m → Module.finrank ℂ ↥(fixed (pairAt Pa Pb w) (I2 a (n - a) w)) ≤ m →
  (∀ y, G y ∈ pairSpace s₁.space s₂.space ∧ G y ∈ fixed (pairRt a (n - a) w) (d.lev a w)) →
  (locM w ((d.betaL a ha).m w))^[m] G ≠ 0 →
  ∃ (s : Finset (Fin (n / 2))) (h : LocData.admitted n a s) (ξa : Fin a → ℂˣ) (ξb : Fin (n - a) → ℂˣ), JEig Pa Pb w (d.ϖ w) ξa ξb ∧
    ((d.c w).sum fun x t => t * (-qh w) ^ (-vRes n a (lOf x) s) * ev2 w ξa ξb (restr x _ h.2.1) (restr x _ h.2.2)) ≠ 0
def LocTOf : Prop := LocPow → ReadT → LocT
def LocS : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (d : LocData E n), d.Ok → ∀ a (ha : a ≤ n) (μ : HChar E) (s₁ : Tr E a) (s₂ : Tr E (n - a))
  (Pa : Pre E a) (Pb : Pre E (n - a)) (D : Pre E n), Ctx μ s₁ s₂ Pa Pb D → ∀ w ∈ d.S₀, d.μ w = μ.loc w →
  ∀ (m : ℕ) (G : d.kap w → H E a (n - a) → ℂ) (P : SmIrr (GLw n w)),
  (∀ τ : SmIrr (GLw n w), GlobalTheory.SmGL.IsSubquotient τ.ρ (prodAt D w) → IsEmpty (τ.ρ.Equiv P.ρ) →
    ∀ y ∈ fixed τ.ρ (d.K' w), hk τ.ρ (d.K' w) (d.e w) y = 0) →
  Module.finrank ℂ ↥(fixed (prodAt D w) (d.K' w)) < m →
  (∀ y, G y ∈ pairSpace s₁.space s₂.space ∧ G y ∈ fixed (pairRt a (n - a) w) (d.lev a w)) →
  (locM w ((d.betaL a ha).m w))^[m] G ≠ 0 → GlobalTheory.SmGL.IsSubquotient P.ρ (prodAt D w)
def LocSOf : Prop := LocPow → ReadS → LocS
def CjUniq : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], GlobalTheory.BCT.Unr E → ∀ (w : Pl E) (s : w.adicCompletion E →+* w.adicCompletion E)
  (ϖ : w.adicCompletion E) (q : ℕ), (∀ x : E, s (algebraMap E _ x) = algebraMap E _ (IsCMField.complexConj E x)) →
  IsUnramInv ϖ s q → s = cj w
def LevGood : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n a b : ℕ), a + b = n → ∀ (μ : HChar E) (s₁ : Tr E a) (s₂ : Tr E b) (Pa : Pre E a) (Pb : Pre E b)
  (D : Pre E n), Ctx μ s₁ s₂ Pa Pb D → ∀ (w : Pl E) (G : H E a b → ℂ), μ.UnrAt w → G ∈ pairSpace s₁.space s₂.space → G ≠ 0 →
  G ∈ fixed (pairRt a b w) (K2 a b w) → GlobalTheory.LGrp.IsSpherical (prodAt D w) (GlobalTheory.LFun.KGL w n)
def LevGoodOf : Prop := ReadLev → LevGood
def LevConj : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n a b : ℕ) (h : a + b = n) (μ : HChar E) (s₁ : Tr E a) (s₂ : Tr E b) (Pa : Pre E a) (Pb : Pre E b)
  (D : Pre E n), Ctx μ s₁ s₂ Pa Pb D → ∀ (w u : Pl E) (K : Subgroup (GLw n u)) (L : Subgroup (GLw a w × GLw b w)) (G : H E a b → ℂ),
  IsOpen (K : Set (GLw n u)) → IsCompact (K : Set (GLw n u)) →
  (∀ m X, blk h u m X ∈ K → μ.loc u (GeneralLinearGroup.det m.1 ^ b * GeneralLinearGroup.det m.2 ^ a) = 1 ∧
    ∃ m' ∈ L, embW a u m.1 = embT a w m'.1 ∧ embW b u m.2 = embT b w m'.2) →
  G ∈ pairSpace s₁.space s₂.space → G ≠ 0 → HasLev G → G ∈ fixed (pairRtT a b w) L → GlobalTheory.LGrp.IsSpherical (prodAt D u) K
def LevConjOf : Prop := ReadLev → LevConj
end UpperTheory.BaseChangeIdentities.GelfandReading
end


