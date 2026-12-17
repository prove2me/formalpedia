-- Prove2me | Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:01:58.922601+00:00
-- url     : https://prove2.me/theorems/213b2fc3-6347-5ab6-b08b-774a284b014e
-- title:
--   Is Nonarchimedean W
-- statement:
--   Definitions and structural lemmas for Is Nonarchimedean W, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsNonarchimedeanW.lean

import Mathlib
import Definitions.hex_a0.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorAtZero
import Definitions.hex_38.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NatCastNeZeroG
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_10.hex_94.Thm_GlobalTheory_HTLat_OmegaRank_Corr_comp
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_MoveCalc_Carry_comp
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_b7.hex_e8.Thm_GlobalTheory_PolFan_IsCone_comp
import Theorems.hex_93.hex_6e.Thm_GlobalTheory_PolFan_IsFine_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_e9.hex_95.Thm_GlobalTheory_ShFam_Descent_BM_comp
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_UnipotentInvariant_BiInvariant_transpose
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag
open GlobalTheory.WholeFlag
namespace GlobalTheory.ConstLat
section Linear
variable {K : Type} [Field K] (w : AbsoluteValue K ℝ)
def supN {n : ℕ} (x : Fin n → K) : ℝ := ⨆ i, w (x i)
def colMinor {n g : ℕ} (H : Matrix (Fin n) (Fin g) K) (S : Finset (Fin g)) : ℝ :=
  ⨆ σ : S → Fin n, w (H.submatrix σ Subtype.val).det
open Classical in

def blkLe {ι : Type} {g : ℕ} (β : Fin g → ι) (i : Fin g) : Finset (Fin g) :=
  Finset.univ.filter fun l => l ≤ i ∧ β l = β i
open Classical in

def blkLt {ι : Type} {g : ℕ} (β : Fin g → ι) (i : Fin g) : Finset (Fin g) :=
  Finset.univ.filter fun l => l < i ∧ β l = β i
end Linear
def compl {R : Type} [CommRing R] {g : ℕ} (U : Matrix (Fin (g + g)) (Fin g) R) (L : Matrix (Fin g) (Fin (g + g)) R)
    (Ji : Matrix (Fin (g + g)) (Fin (g + g)) R) : Matrix (Fin (g + g)) (Fin (g + g)) R :=
  Matrix.of fun i k => Fin.addCases (motive := fun _ => R) (fun l => U i l) (fun l => (Ji * L.transpose) i l.rev) k
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
def AtTest (V : Cover Y) (W : Y.X.Opens) (p : ℕ)
    (Q : ∀ (v : HeightOneSpectrum (𝓞 F)) (e : Ext v), AlgPt Y → (Sp (AlgebraicClosure F) ⟶ V.G) → (Sp e.O ⟶ V.X) → Prop) :
    Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 F)), resP v = p → ∀ (e : Ext v) (y : AlgPt Y), below y.1 ∈ W →
    ∀ (z : Sp (AlgebraicClosure F) ⟶ V.G) (yt : Sp e.O ⟶ V.X), z ≫ V.π = y.1 → spMap e.O.subtype ≫ yt = z ≫ V.j →
      Q v e y z yt
variable {C : CxSt F} {g : ℕ}
def LineBase (V : Cover Y) (d : Y.X → Fin g → Y.Fnˣ) (A : Fin g → Adl C Y) (p : ℕ) : Prop :=
  (∀ i y, UnitAt y (genAt (A i).D y * d y i)) ∧
    ∃ (L : Fin g → LB V.X) (m : ℕ), 0 < m ∧ ∀ i, (L i).IsLB ∧
      NormsAt V (L i) p ⊤ (fun y => genAt (A i).D y ^ m) fun v e y => m * (A i).lg v e y
def ChartReg (V : Cover Y) (U : V.X.Opens) (H : Matrix (Fin (g + g)) (Fin g) V.G.functionField)
    (T : Y.X → Matrix (Fin g) (Fin g) Y.Fn) : Prop :=
  ∀ z : V.G, V.j z ∈ U → ∀ k l, RegAt z ((H * ((T (V.π z)).map V.φ)⁻¹) k l)
def MinorNorm (V : Cover Y) (W : Y.X.Opens) (U : V.X.Opens) (H : Matrix (Fin (g + g)) (Fin g) V.G.functionField)
    (d : Y.X → Fin g → Y.Fnˣ) (T : Y.X → Matrix (Fin g) (Fin g) Y.Fn) (A : Fin g → Adl C Y) (p : ℕ) : Prop :=
  AtTest V W p fun v e y z yt => ⊤ ≤ yt ⁻¹ᵁ U → 0 < colMinor e.w (valMat V H (T (below y.1)) z) Finset.univ ∧
    ∀ i, (A i).lg v e y = Real.log (e.w (valAt y.1 (genAt (A i).D (below y.1) * d (below y.1) i))) +
      Real.log (colMinor e.w (valMat V H (T (below y.1)) z) (Finset.Iic i)) -
        Real.log (colMinor e.w (valMat V H (T (below y.1)) z) (Finset.Iio i))
def BlockNorm {ι : Type} (V : Cover Y) (W : Y.X.Opens) (U : V.X.Opens)
    (H : Matrix (Fin (g + g)) (Fin g) V.G.functionField) (d : Y.X → Fin g → Y.Fnˣ)
    (T : Y.X → Matrix (Fin g) (Fin g) Y.Fn) (A : Fin g → Adl C Y) (β : Fin g → ι) (sh : ι → ℝ) (p : ℕ) : Prop :=
  AtTest V W p fun v e y z yt => ⊤ ≤ yt ⁻¹ᵁ U →
    ∀ i, (A i).lg v e y = Real.log (e.w (valAt y.1 (genAt (A i).D (below y.1) * d (below y.1) i))) +
      Real.log (colMinor e.w (valMat V H (T (below y.1)) z) (blkLe β i)) -
        Real.log (colMinor e.w (valMat V H (T (below y.1)) z) (blkLt β i)) +
          sh (β i) * Real.log (e.w (p : AlgebraicClosure F))
def IsoAgree (V : Cover Y) (W : Y.X.Opens) {ι : Type} (U : ι → V.X.Opens)
    (H : ι → Matrix (Fin (g + g)) (Fin g) V.G.functionField) (T : Y.X → Matrix (Fin g) (Fin g) Y.Fn)
    (J : Matrix (Fin (g + g)) (Fin (g + g)) ℤ) (p k : ℕ) : Prop :=
  AtTest V W p fun _ e y z yt => ∀ a, ⊤ ≤ yt ⁻¹ᵁ U a →
    (∀ u u' : Fin g → AlgebraicClosure F, supN e.w ((valMat V (H a) (T (below y.1)) z).mulVec u) ≤ 1 →
      supN e.w ((valMat V (H a) (T (below y.1)) z).mulVec u') ≤ 1 →
      e.w (dotProduct ((valMat V (H a) (T (below y.1)) z).mulVec u)
        ((J.map (Int.castRingHom (AlgebraicClosure F))).mulVec ((valMat V (H a) (T (below y.1)) z).mulVec u'))) ≤
        e.w (p : AlgebraicClosure F) ^ k) ∧
    ∀ b, ⊤ ≤ yt ⁻¹ᵁ U b → ∀ u : Fin g → AlgebraicClosure F,
      supN e.w ((valMat V (H a) (T (below y.1)) z).mulVec u) ≤ 1 →
      supN e.w ((valMat V (H b) (T (below y.1)) z).mulVec u - (valMat V (H a) (T (below y.1)) z).mulVec u) ≤
        e.w (p : AlgebraicClosure F) ^ k
def EqData {E : Type} [Field E] [NumberField E] (A A' : Fin g → Adl C Y) (β : Fin g → (E →+* F)) (sh : (E →+* F) → ℝ)
    (ρ : 𝓞 E →+* Matrix (Fin (g + g)) (Fin (g + g)) ℤ) (J : Matrix (Fin (g + g)) (Fin (g + g)) ℤ) (p k : ℕ) : Prop :=
  ∃ (V : Cover Y) (W : Y.X.Opens) (ι : Type) (U : ι → V.X.Opens) (H : ι → Matrix (Fin (g + g)) (Fin g) V.G.functionField)
    (d : Y.X → Fin g → Y.Fnˣ) (T : Y.X → Matrix (Fin g) (Fin g) Y.Fn), genericPoint Y.X ∈ W ∧
    (∀ x : V.X, ¬ IsUnit (p : V.X.presheaf.stalk x) → ∃ a, x ∈ U a) ∧
    (∀ y, (T y).BlockTriangular id ∧ ∀ i, T y i i = (d y i : Y.Fn)) ∧
    LineBase V d A p ∧ LineBase V d A' p ∧
    (∀ a, ChartReg V (U a) (H a) T ∧ MinorNorm V W (U a) (H a) d T A p ∧ BlockNorm V W (U a) (H a) d T A' β sh p) ∧
    IsoAgree V W U H T J p k ∧
    AtTest V W p fun _ e y z yt => ∀ a, ⊤ ≤ yt ⁻¹ᵁ U a → ∀ (α : 𝓞 E) (u : Fin g → AlgebraicClosure F),
      supN e.w ((valMat V (H a) (T (below y.1)) z).mulVec u) ≤ 1 →
      supN e.w (((ρ α).map (Int.castRingHom (AlgebraicClosure F))).mulVec ((valMat V (H a) (T (below y.1)) z).mulVec u) -
        (valMat V (H a) (T (below y.1)) z).mulVec fun l => algebraMap F (AlgebraicClosure F) (β l (α : E)) * u l) ≤
        e.w (p : AlgebraicClosure F) ^ k
def SecondLat {N : ℕ} (J : Matrix (Fin N) (Fin N) ℤ) (p n : ℕ) (P Q : Matrix (Fin N) (Fin N) F) : Prop :=
  P * Q = 1 ∧ (∀ i j, IsIntegral ℤ ((n : F) * P i j) ∧ IsIntegral ℤ ((n : F) * Q i j)) ∧
    ∃ s : ℕ, s.Coprime p ∧ ∀ i j, IsIntegral ℤ ((s : F) * (Q.transpose * J.map (Int.castRingHom F) * Q) i j) ∧
      IsIntegral ℤ ((s : F) * (P * (J.map (Int.castRingHom F))⁻¹ * P.transpose) i j)
def EigBasis {E : Type} [Field E] [NumberField E] {N : ℕ} (ρ : 𝓞 E →+* Matrix (Fin N) (Fin N) ℤ)
    (J : Matrix (Fin N) (Fin N) ℤ) (sh : (E →+* F) → ℝ) (p n : ℕ) (P Q : Matrix (Fin N) (Fin N) F) : Prop :=
  SecondLat J p n P Q ∧ ∃ (b : Fin N → (E →+* F)) (α : 𝓞 E),
    P * (ρ α).map (Int.castRingHom F) * Q = Matrix.diagonal (fun r => b r (α : E)) ∧
    (∀ σ τ : E →+* F, σ ≠ τ → σ (α : E) ≠ τ (α : E) ∧ IsIntegral ℤ ((n : F) / (σ (α : E) - τ (α : E)))) ∧
    ∀ v : HeightOneSpectrum (𝓞 F), resP v = p → ∀ (e : Ext v) (τ : E →+* F) (y : Fin N → AlgebraicClosure F),
      (∀ r, b r ≠ τ → y r = 0) →
        supN e.w y = e.w (p : AlgebraicClosure F) ^ sh τ * supN e.w ((Q.map (algebraMap F (AlgebraicClosure F))).mulVec y)
def RelData (A A' : Fin g → Adl C Y) (p n k : ℕ) : Prop :=
  ∃ (V : Cover Y) (W : Y.X.Opens) (ι : Type) (U : ι → V.X.Opens) (H : ι → Matrix (Fin (g + g)) (Fin g) V.G.functionField)
    (d : Y.X → Fin g → Y.Fnˣ) (T : Y.X → Matrix (Fin g) (Fin g) Y.Fn) (J : Matrix (Fin (g + g)) (Fin (g + g)) ℤ)
    (P Q : Matrix (Fin (g + g)) (Fin (g + g)) F), IsUnit J.det ∧ SecondLat J p n P Q ∧ genericPoint Y.X ∈ W ∧
    (∀ x : V.X, ¬ IsUnit (p : V.X.presheaf.stalk x) → ∃ a, x ∈ U a) ∧
    (∀ y, (T y).BlockTriangular id ∧ ∀ i, T y i i = (d y i : Y.Fn)) ∧
    LineBase V d A p ∧ LineBase V d A' p ∧
    (∀ a, ChartReg V (U a) (H a) T ∧ MinorNorm V W (U a) (H a) d T A p ∧
      ChartReg V (U a) (P.map (V.φ.comp (algebraMap F Y.Fn)) * H a) T ∧
      MinorNorm V W (U a) (P.map (V.φ.comp (algebraMap F Y.Fn)) * H a) d T A' p) ∧
    IsoAgree V W U H T J p k
def FrameOn (V : Cover Y) (W : Y.X.Opens) (U : V.X.Opens) (H : Matrix (Fin (g + g)) (Fin g) V.G.functionField)
    (d : Y.X → Fin g → Y.Fnˣ) (T : Y.X → Matrix (Fin g) (Fin g) Y.Fn) (A : Fin g → Adl C Y) (p : ℕ)
    (Um : Matrix (Fin (g + g)) (Fin g) V.X.functionField) (Lf : Matrix (Fin g) (Fin (g + g)) V.X.functionField)
    (c : Fin g → V.G.functionFieldˣ) : Prop :=
  Lf * Um = 1 ∧ (∀ x ∈ U, ¬ IsUnit (p : V.X.presheaf.stalk x) → ∀ k l, RegAt x (Um k l) ∧ RegAt x (Lf l k)) ∧
    (∀ i (z : V.G), V.j z ∈ U → UnitAt z (V.φ (genAt (A i).D (V.π z)) * c i)) ∧
    AtTest V W p fun v e y z yt => ⊤ ≤ yt ⁻¹ᵁ U →
      (∀ i, (A i).lg v e y = Real.log (e.w (valAt z (V.φ (genAt (A i).D (below y.1)) * (c i : V.G.functionField))))) ∧
      ∃ B : Matrix (Fin g) (Fin g) (AlgebraicClosure F), B.BlockTriangular id ∧
        (∀ i, B i i = valAt z (V.φ (d (below y.1) i : Y.Fn) / (c i : V.G.functionField))) ∧
        Um.map (valAt (z ≫ V.j)) = valMat V H (T (below y.1)) z * B
def DualAt (A B : Fin g → Adl C Y) (p : ℕ) : Prop :=
  (∀ k x, UnitAt x (genAt (B k).D x * genAt (A (Fin.rev k)).D x)) ∧
    ∀ k v, resP v = p → ∀ (e : Ext v) (y : AlgPt Y), (B k).lg v e y = -(A (Fin.rev k)).lg v e y +
      Real.log (e.w (valAt y.1 (genAt (B k).D (below y.1) * genAt (A (Fin.rev k)).D (below y.1))))
end GlobalTheory.ConstLat
end


