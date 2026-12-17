-- Prove2me | Definitions.hex_52.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_WeightLOf
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_WeightLOf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T18:56:19.719227+00:00
-- url     : https://prove2.me/theorems/52974099-eb15-5a61-90c7-8ac3d7b90c76
-- title:
--   Weight LOf
-- statement:
--   Definitions and structural lemmas for Weight LOf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/FrameReading/WeightLOf.lean

import Definitions.hex_ab.hex_06.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_FGLeaf
import Definitions.hex_93.hex_0e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameA
import Definitions.hex_05.hex_61.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameL
import Definitions.hex_86.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_GammaZetaNablaCancel
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_a3.hex_17.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_blk
import Theorems.hex_a9.hex_6b.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_gamma_zeta_nabla_cancel
import Theorems.hex_9f.hex_89.Thm_Formalism_FourierDecayAlt_P_Ux11_loc
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_65.hex_48.Thm_GlobalTheory_AutMult_IsIsotypicAlg_refl
import Theorems.hex_54.hex_6c.Thm_GlobalTheory_CuspMult_IsFinIso_refl
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_d1.hex_18.Thm_GlobalTheory_FramedBaseChange_refl
import Theorems.hex_7a.hex_5a.Thm_GlobalTheory_GaugeEx_HermMod_Scales_id
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_7e.hex_6b.Thm_GlobalTheory_LvT_Shared_refl
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_24.hex_aa.Thm_GlobalTheory_UnitLemma_Desc_FieldIdem_map
import Theorems.hex_de.hex_dc.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_refl
import Theorems.hex_b9.hex_f0.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_id
import Theorems.hex_3d.hex_41.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_refl
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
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
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.LFun
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcB.F.Eig
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
namespace PositivityTheory.Rg.BcB.F.FG
attribute [local instance] borelG borelF borelA GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
def GoodL : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], GlobalTheory.BCT.Unr E → ∀ (n a : ℕ) (ha : a ≤ n)
  (π : Submodule ℂ (UA E n → ℂ)), IsAutRepU π → ∀ (μ : HChar E) (e : InfinitePlace E → ℤ), IsMu μ e →
  ∀ (Sec : Set (Pl E)), IsSection Sec → ∀ d : LocData E n, d.Ok → (↑d.P : Set (Pl E)) ⊆ Sec → (∀ w, d.μ w = μ.loc w) →
  (∀ w, IsUnifV E w (d.ϖ w : w.adicCompletion E)) → (∀ w ∈ Sec, w ∉ d.S₀ → w ∉ d.Bad → μ.UnrAt w) →
  ∀ (σ : ∀ w : Pl E, SmIrr (UL n w)), (∀ w ∈ Sec, IsCompU π w (σ w) ∧ fixed (σ w).ρ (d.KU w) ≠ ⊥) →
  ∀ (l₁ : InfinitePlace E → DomWeight a) (l₂ : InfinitePlace E → DomWeight (n - a)) (μ₁ : Measure (GA E a))
    (μ₂ : Measure (GA E (n - a))) (μa : Measure (PositivityTheory.RgTw.G a)) (μb : Measure (PositivityTheory.RgTw.G (n - a)))
    (A : Arch E a (n - a) l₁ l₂ μ₁ μ₂ μa μb) (s₁ : Tr E a) (s₂ : Tr E (n - a)) (Pa : Pre E a) (Pb : Pre E (n - a)) (D : Pre E n),
  Ctx μ s₁ s₂ Pa Pb D → IsLev (d.lev a) → IsLev (d.lev₂ a) →
  ∀ (I : Type) (G : I × (∀ w : d.P, d.kap w) → H E a (n - a) → ℂ), G ≠ 0 →
  (∀ j, G j ∈ pairSpace s₁.space s₂.space) → (∀ j, OfLev Sec (d.lev a) (d.lev₂ a) (G j)) →
  (∀ w ∈ Sec, d.Good w → ∀ (k : ℕ) (intersection_update_fsHerm_neg_one : Bool),
    convF A.ν (fm Sec d.P (A.blk (∀ w : d.P, d.kap w)) (Equiv.refl _) (d.hL a ha w k intersection_update_fsHerm_neg_one)) G =
      twTr (σ w).ρ (KL n w) (KL n w) (d.hU w k) LinearMap.id • G) →
  ∀ᶠ w : Pl E in cofinite, IsSplitAt w → D.SplitAt π w
def WeightL : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], GlobalTheory.BCT.Unr E → ∀ n : ℕ, 1 ≤ n →
  ∀ π : Submodule ℂ (UA E n → ℂ), IsAutRepU π → ∀ (μ : HChar E) (e : InfinitePlace E → ℤ), IsMu μ e →
  ∀ (lam : InfinitePlace E → DomWeight n), (∀ v, HasWeightAt π v.embedding (lam v)) → ∀ (a b : ℕ)
    (l₁ : InfinitePlace E → DomWeight a) (l₂ : InfinitePlace E → DomWeight b),
  (∀ v, (infOfWeight (l₁ v)).map (· + (b : ℂ) * (e v : ℂ) / 2) + (infOfWeight (l₂ v)).map (· + (a : ℂ) * (e v : ℂ) / 2) =
    infOfWeight (lam v)) →
  ∀ (s₁ : Tr E a) (s₂ : Tr E b) (Pa : Pre E a) (Pb : Pre E b) (D : Pre E n), Ctx μ s₁ s₂ Pa Pb D →
  (∀ τ, HasInfCharGL s₁.space τ (mOf (fun v => PositivityTheory.RgBcC.infOf (l₁ v).w) τ)) →
  (∀ τ, HasInfCharGL s₂.space τ (mOf (fun v => PositivityTheory.RgBcC.infOf (l₂ v).w) τ)) →
  (∃ G ∈ pairSpace s₁.space s₂.space, G ≠ 0) → ∀ τ lam', HasWeightAt π τ lam' → ∑ j, D.m j τ = infOfWeight lam'
def GoodLOf : Prop := ReadSplit → FmOne → ActHecke → LocOk → ConjFix → USat → CtHecke → GoodL
def WeightLOf : Prop := InfTree → gamma_zeta_nabla_cancel.RegDom → JoinInf → TreeInf → WeightJoin → WeightL
end PositivityTheory.Rg.BcB.F.FG
end


