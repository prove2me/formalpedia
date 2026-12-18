-- Prove2me | Definitions.hex_ad.hex_af.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_GrowthWeightBounds_GrowthPiAt
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_GrowthWeightBounds_GrowthPiAt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T19:47:07.810735+00:00
-- url     : https://prove2.me/theorems/adaf9a55-fca8-5bb2-be0b-261c708c9d07
-- title:
--   Growth Pi At
-- statement:
--   Definitions and structural lemmas for Growth Pi At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/GrowthWeightBounds/GrowthPiAt.lean

import Definitions.hex_d4.hex_88.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameBoundSpaces_KBsLev
import Definitions.hex_e0.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RGrowthPiJ
import Definitions.hex_b7.hex_61.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_ExtraTop
import Definitions.hex_90.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_UniqueSaturation_DescentOffPrescribedPlaces
import Definitions.hex_c1.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_NoAccumS
import Definitions.hex_ac.hex_17.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_LimitbLem
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_a3.hex_17.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_blk
import Theorems.hex_d6.hex_43.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_good
import Theorems.hex_6c.hex_18.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_OD_good
import Theorems.hex_9f.hex_89.Thm_Formalism_FourierDecayAlt_P_Ux11_loc
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_54.hex_a6.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_good
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_64.hex_dd.Thm_GlobalTheory_FlatNorm_Generates_restrict
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace
import Theorems.hex_7a.hex_5a.Thm_GlobalTheory_GaugeEx_HermMod_Scales_id
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_61.hex_a1.Thm_GlobalTheory_RealWeil_Sm_good
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_6b.hex_d5.Thm_GlobalTheory_WeilMul_CommV_restrict
import Theorems.hex_b9.hex_f0.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_id
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_56.hex_09.Thm_GroundTheory_Automorphic_UnitaryRep_IsInvariant_topologicalClosure
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
open PositivityTheory.Rg.BcB.One PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.SpectralAccumulation
open PositivityTheory.Rg.BcN.F2 PositivityTheory.Rg.Bc.ArchbcB.B
open PositivityTheory.Rg.BcB.Desc PositivityTheory.AutomorphicGaloisHodgeTate.D
namespace PositivityTheory.Rg.BcB.F.FrE
attribute [local instance] borelG borelF borelA borelH GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
section Pi
variable {a b : ℕ}
def piG (D : Dom E a b) (π : CuspSub E a) (ι : Type) [Fintype ι] : Submodule ℂ (Hs (ι := ι) D) :=
  (Submodule.span ℂ {f | ∀ i, ∃ ψ ∈ π.V, ∃ u : ℝ → ℂ, Continuous u ∧ HasCompactSupport u ∧
    (f i : H E a b → ℂ) =ᵐ[D.ν] fun x => ψ.1 x.1 * u (logAbs x.1.val.det)}).topologicalClosure
def TwTrG (μ : Measure (H E a b)) (π : CuspSub E a) (φ : H E a b → ℂ) (t : ℂ) : Prop :=
  ∃ L : π.V →ₗ[ℂ] π.V, (∀ (ψ : π.V) x, (L ψ).1.1 x = ∫ y, φ y * ψ.1.1 (thetaA E a (x * y.1)) ∂μ) ∧
    FiniteDimensional ℂ (LinearMap.range L) ∧
    t = LinearMap.trace ℂ (LinearMap.range L) (L.restrict fun x _ => LinearMap.mem_range_self L x)
def FinOnG (μ : Measure (H E a b)) (π : CuspSub E a) (φ : H E a b → ℂ) : Prop :=
  ∃ W : Submodule ℂ (Sm E a), W ≤ π.V ∧ FiniteDimensional ℂ W ∧ ∀ u : ℝ → ℂ, Continuous u → ∀ ψ ∈ π.V,
    ∃ ψ' ∈ W, ∀ x, ψ'.1 x = ∫ y, φ y * u (logAbs y.1.val.det) * ψ.1 (x * y.1) ∂μ
def GrowthPiAt (D : Dom E a b) (μ₁ : Measure (GA E a)) (μ₂ : Measure (GA E b)) (π : CuspSub E a) : Prop :=
  ∀ (ι : Type) [Fintype ι] (Φ₁ Φ₂ : Matrix ι ι (H E a b → ℂ)) (T₁ T₂ : Hs (ι := ι) D →L[ℂ] Hs (ι := ι) D) (M : Matrix ι ι ℂ)
    (r₀ r₁ ε : ℝ), IsTestM Φ₁ → IsTestM Φ₂ → (∀ i j, FinOnG D.μ π (Φ₁ i j)) → IsROp D Φ₁ T₁ → IsROp D Φ₂ T₂ → 0 ≤ r₀ → 0 ≤ r₁ →
    0 < ε → ∃ (C : ℝ) (N : ℕ), ∀ (k : ℕ) (U : Hs (ι := ι) D →L[ℂ] Hs (ι := ι) D) (Φ : Matrix ι ι (H E a b → ℂ)) (t : ℂ),
      IsTestM Φ → IsROp D Φ (T₁ * U * T₂) → (∀ f ∈ piG D π ι, U f ∈ piG D π ι) → (∀ f ∈ (piG D π ι)ᗮ, U f ∈ (piG D π ι)ᗮ) →
      D4.IsTest2J (trM Φ M) (r₀ + k * r₁) → TwTrG D.μ π (trM Φ M) t →
      ‖ellSum2 μ₁ μ₂ (trM Φ M) - t / 2‖ ≤ C * (1 + k) ^ N * ‖U ∘L (piG D π ι)ᗮ.subtypeL‖ + C * ‖U‖ * ε ^ k
end Pi
structure Frame0 (hR : Rd.ReadLimit) (π : CuspSub E n) : Type 1 where
  lam : InfinitePlace E → DomWeight n
  hlam : ∀ v, π.HasInfChar v.embedding (infOfWeight (lam v))
  μ : HChar E
  e : InfinitePlace E → ℤ
  hμ : IsMu μ e
  Sec : Set (Pl E)
  hSec : IsSection Sec
  d₀ : LocData E n
  ok₀ : d₀.Ok
  T₀ : d₀.T = ∅
  Bad₀ : d₀.Bad = ∅
  μloc : ∀ w, d₀.μ w = μ.loc w
  unif : ∀ w, IsUnifAt (d₀.ϖ w) ∧ IsUnifV E w (d₀.ϖ w : w.adicCompletion E)
  S₀ : ∀ w ∈ d₀.S₀, w ∈ Sec ∧ IsSplitAt w
  good : ∀ w ∈ Sec, w ∉ d₀.S₀ → w ∉ d₀.Bad → (∃ B, (CG.mk π).HasSat w B) ∧ μ.UnrAt w
  K'_lev : ∀ w ∈ d₀.S₀, IsLevel (MonoidHom.id _) (KL n w) ((d₀.K' w).subgroupOf (UL n w))
  τ : ∀ w : Pl E, SmIrr (GLw n w)
  hτ : ∀ w, π.IsLocComp w (τ w)
  τ_fix : ∀ w ∈ d₀.S₀, ∃ y ∈ fixed (τ w).ρ (d₀.K' w), y ≠ 0
  u₁ : ∀ a, GL (Fin a) E
  u₂ : ∀ a, GL (Fin (n - a)) E
  hu : ∀ a, IsTransl (u₁ a) ∧ IsTransl (u₂ a)
  C : Chain μ e lam
  A : ∀ i : C.ι, Arch E (C.a i) (n - C.a i) (C.l₁ i) (C.l₂ i) (C.μG (C.a i)) (C.μG (n - C.a i)) (C.νC (C.a i)) (C.νC (n - C.a i))
  K : ∀ w : Pl E, Subgroup (GLw n w)
  hK : F5.IsLevel K
  Kc : ∀ w, IsCompact (K w : Set (GLw n w))
  K_good : ∀ w : Pl E, (∀ u ∈ d₀.S₀ ∪ d₀.Bad, u.under (𝓞 (maximalRealSubfield E)) ≠ w.under (𝓞 (maximalRealSubfield E))) →
    K w = GlobalTheory.LFun.KGL w n
  K_bad : ∀ a (ha : a ≤ n), ∀ w ∈ d₀.S₀ ∪ d₀.Bad, ∀ m X, blk (Nat.add_sub_of_le ha) w m X ∈ K w →
    m ∈ d₀.L a w ∧ μ.loc w (GeneralLinearGroup.det m.1 ^ (n - a) * GeneralLinearGroup.det m.2 ^ a) = 1
  K_conj : ∀ a (ha : a ≤ n), ∀ w ∈ d₀.S₀ ∪ d₀.Bad, IsSplitAt w → ∀ u, ConjPl w u → ∀ m X, blk (Nat.add_sub_of_le ha) u m X ∈ K u →
    μ.loc u (GeneralLinearGroup.det m.1 ^ (n - a) * GeneralLinearGroup.det m.2 ^ a) = 1 ∧
      ∃ m' ∈ d₀.L a w, embW a u m.1 = embT a w m'.1 ∧ embW (n - a) u m.2 = embT (n - a) w m'.2
  i₀ : C.ι
  a₀ : C.a i₀ = n
  c₀ : C.c i₀ ≠ 0
  mid : ∀ i, i ≠ i₀ → 0 < C.a i ∧ C.a i < n
  lefM : (A i₀).Ma = fun v => lefE _ (C.l₁ i₀ v).w
  lefT : ∀ v, HEq ((A i₀).Ta v) (lefT _ (C.l₁ i₀ v).w)
  gp : GrowthPiAt (A i₀).D (C.μG (C.a i₀)) (C.μG (n - C.a i₀)) (a₀.symm ▸ π)
  L_fix : ∃ ψ ∈ (a₀.symm ▸ π : CuspSub E (C.a i₀)).V, ψ ≠ 0 ∧ ∀ k ∈ lev₁ Sec d₀ (C.a i₀), finRep E _ k ψ = ψ
  Wx₁ : Submodule ℂ (Kinf E (C.a i₀) → ℂ)
  Wx₂ : Submodule ℂ (Kinf E (n - C.a i₀) → ℂ)
  hWx : FiniteDimensional ℂ Wx₁ ∧ FiniteDimensional ℂ Wx₂ ∧ (fun _ => 1) ∈ Wx₁ ∧ (fun _ => 1) ∈ Wx₂
  pack : Rd.B.PackAt E _ _ (A i₀).Ma (A i₀).Mb Wx₁ Wx₂
  Ωx₁ : ∀ M : ℕ, Set (Submodule ℂ (Kinf E M → ℂ))
  Ωx₂ : ∀ M : ℕ, Set (Submodule ℂ (Kinf E M → ℂ))
  hΩx : KTypes E Ωx₁ ∧ KTypes E Ωx₂
  Θx₁ : Subgroup (GL (Fin (C.a i₀)) (Af E)) → Subgroup (GL (Fin (n - C.a i₀)) (Af E)) → ∀ M : ℕ, Set (Subgroup (GL (Fin M) (Af E)))
  Θx₂ : Subgroup (GL (Fin (C.a i₀)) (Af E)) → Subgroup (GL (Fin (n - C.a i₀)) (Af E)) → ∀ M : ℕ, Set (Subgroup (GL (Fin M) (Af E)))
  hx : ∀ (K₁ : Subgroup (GL (Fin (C.a i₀)) (Af E))) (K₂ : Subgroup (GL (Fin (n - C.a i₀)) (Af E))),
    IsOpen (K₁ : Set (GL (Fin (C.a i₀)) (Af E))) → IsOpen (K₂ : Set (GL (Fin (n - C.a i₀)) (Af E))) →
    Levels E (Θx₁ K₁ K₂) ∧ Levels E (Θx₂ K₁ K₂) ∧ SpectralAccumulation.LimAtS E _ _ Wx₁ Wx₂ Ωx₁ Ωx₂ K₁ K₂ (Θx₁ K₁ K₂) (Θx₂ K₁ K₂)
  W : ∀ N : ℕ, Submodule ℂ (Kinf E N → ℂ)
  hW : ∀ N, FiniteDimensional ℂ (W N)
  W_join : ∀ (i : C.ι) (s₁ : Tr E (C.a i)) (s₂ : Tr E (n - C.a i)) Pa Pb (D : Pre E n), Ctx μ s₁ s₂ Pa Pb D →
    s₁.AllLeaves (fun M V => M = 0 ∨ ∃ K', ∃ W' ∈ rlΩ₁ hR E _ _ (A i).Ma (A i).Mb M ∪ {W' | i = i₀ ∧ W' ∈ Ωx₁ M}, HasType K' W' V) →
    s₂.AllLeaves (fun M V => M = 0 ∨ ∃ K', ∃ W' ∈ rlΩ₂ hR E _ _ (A i).Ma (A i).Mb M ∪ {W' | i = i₀ ∧ W' ∈ Ωx₂ M}, HasType K' W' V) →
    ∀ j, HasKType (W (D.N j)) (D.V j)
namespace Frame0
variable {hR : Rd.ReadLimit} {π : CuspSub E n} (F₀ : Frame0 hR π)
abbrev π' : CuspSub E (F₀.C.a F₀.i₀) := F₀.a₀.symm ▸ π
structure Cand (d : LocData E n) (i : F₀.C.ι) (s₁ : Tr E (F₀.C.a i)) (s₂ : Tr E (n - F₀.C.a i)) (Pa : Pre E (F₀.C.a i))
    (Pb : Pre E (n - F₀.C.a i)) (D : Pre E n) : Prop where
  ctx : Ctx F₀.μ s₁ s₂ Pa Pb D
  leaves₁ : s₁.AllLeaves fun M V => M = 0 ∨ ∃ K' ∈ rlΘ₁ hR E _ _ (F₀.A i).Ma (F₀.A i).Mb (lev₁ F₀.Sec d (F₀.C.a i)) (lev₂ F₀.Sec d (F₀.C.a i)) M ∪
    {K' | i = F₀.i₀ ∧ K' ∈ F₀.Θx₁ (lev₁ F₀.Sec d (F₀.C.a F₀.i₀)) (lev₂ F₀.Sec d (F₀.C.a F₀.i₀)) M}, ∃ W' ∈ rlΩ₁ hR E _ _ (F₀.A i).Ma (F₀.A i).Mb M ∪ {W' | i = F₀.i₀ ∧ W' ∈ F₀.Ωx₁ M}, HasType K' W' V
  leaves₂ : s₂.AllLeaves fun M V => M = 0 ∨ ∃ K' ∈ rlΘ₂ hR E _ _ (F₀.A i).Ma (F₀.A i).Mb (lev₁ F₀.Sec d (F₀.C.a i)) (lev₂ F₀.Sec d (F₀.C.a i)) M ∪
    {K' | i = F₀.i₀ ∧ K' ∈ F₀.Θx₂ (lev₁ F₀.Sec d (F₀.C.a F₀.i₀)) (lev₂ F₀.Sec d (F₀.C.a F₀.i₀)) M}, ∃ W' ∈ rlΩ₂ hR E _ _ (F₀.A i).Ma (F₀.A i).Mb M ∪ {W' | i = F₀.i₀ ∧ W' ∈ F₀.Ωx₂ M}, HasType K' W' V
  inf₁ : ∀ τ, HasInfCharGL s₁.space τ (mOf (F₀.A i).χa τ)
  inf₂ : ∀ τ, HasInfCharGL s₂.space τ (mOf (F₀.A i).χb τ)
  vec : ∃ G ∈ pairSpace s₁.space s₂.space, G ≠ 0 ∧ ∃ W₁ W₂, TypeH (lev₁ F₀.Sec d (F₀.C.a i)) (lev₂ F₀.Sec d (F₀.C.a i)) W₁ W₂ G
end Frame0
end PositivityTheory.Rg.BcB.F.FrE
end


