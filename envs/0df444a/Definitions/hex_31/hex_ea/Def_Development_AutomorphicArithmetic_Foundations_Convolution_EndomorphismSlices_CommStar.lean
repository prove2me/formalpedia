-- Prove2me | Definitions.hex_31.hex_ea.Def_Development_AutomorphicArithmetic_Foundations_Convolution_EndomorphismSlices_CommStar
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_EndomorphismSlices_CommStar
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T01:02:45.276145+00:00
-- url     : https://prove2.me/theorems/31ea959f-0c19-55e3-8de4-b231b2c70688
-- title:
--   Comm Star
-- statement:
--   Definitions and structural lemmas for Comm Star, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/EndomorphismSlices/CommStar.lean

import Definitions.hex_fd.hex_52.Def_Development_AutomorphicArithmetic_Foundations_Convolution_EndomorphismSlices_TwTrSum
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_d8.hex_95.Thm_Formalism_PairingDivisionLocalBalance_GeV_one
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_fe.hex_80.Thm_GlobalTheory_Dec_GelfSepProof_gen
import Theorems.hex_eb.hex_fa.Thm_GlobalTheory_Doubling_HasIwasawa_arch
import Theorems.hex_26.hex_08.Thm_GlobalTheory_FinWeil_IsHeis_comm
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_HeckeGal_IsLAdicOf_inv
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_InertParity_Ev_one
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_2a.hex_e6.Thm_GlobalTheory_LFun_UnrAt_inv
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_71.hex_94.Thm_GlobalTheory_Phase_IsMu_inv
import Theorems.hex_44.hex_c2.Thm_GlobalTheory_Phase_Ph_inv
import Theorems.hex_79.hex_ee.Thm_GlobalTheory_Published_SvN_Ops_comm
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_08.hex_e4.Thm_GlobalTheory_SmGL_IsProductIso_comm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_26.hex_9e.Thm_GlobalTheory_SplitFlip_IsCoeffRing_inv
import Theorems.hex_d1.hex_14.Thm_GlobalTheory_SplitFlip_IsRightTranslationIsometric_inv
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_f3.hex_fe.Thm_GlobalTheory_UnitaryTransvection_gen
import Theorems.hex_5e.hex_97.Thm_GroundTheory_Automorphic_HarishChandra_TopClose_one
import Theorems.hex_2f.hex_f6.Thm_GroundTheory_Automorphic_HarishChandra_TopClose_prod
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.LFun
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.Desc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf TypeB TypeH)
open UpperTheory.V.Z.Tf.GlobalTraceComparison
open UpperTheory.V.Af.Bc (cPl)
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
namespace UpperTheory.Zero.ConvolutionTheory.EB
attribute [local instance] borelG borelF borelA borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n a b : ℕ}
def Keeps (B : Block E) (Q : Submodule ℂ B.Hb) : Prop :=
  ∀ (Φ : Matrix B.I B.I (H E B.a B.b → ℂ)) (T : B.Hb →L[ℂ] B.Hb), IsTestM Φ → IsROp B.D Φ T → ∀ f ∈ Q, T f ∈ Q
def Tests (B : Block E) (Q : Submodule ℂ B.Hb) (g : ℕ → B.Hb) : Prop :=
  (∀ j, g j ∈ Qᗮ) ∧
    ∀ j i (M : ℕ), ∫⁻ x, ENNReal.ofReal (wt x ^ (2 * M)) * ‖(g j i : H E B.a B.b → ℂ) x‖ₑ ^ 2 ∂B.D.ν < ⊤
def OrthTo (B : Block E) (g : ℕ → B.Hb) (f : B.I → H E B.a B.b → ℂ) : Prop :=
  ∀ j, ∑ i, ∫ x, starRingEnd ℂ ((g j i : H E B.a B.b → ℂ) x) * f i x ∂B.D.ν = 0
structure GenOk {B : Block E} {Γ : Type} (t : Γ → PT B) : Prop where
  ok : ∀ x, (t x).Ok
  comm : ∀ x y, Commute (t x).op (t y).op
  commStar : ∀ x y, Commute (t x).op (star (t y).op)
structure Eig {B : Block E} {Γ : Type} (t : Γ → PT B) (s : Γ → ℂ) (f : B.I → H E B.a B.b → ℂ) : Prop where
  cont : ∀ i, Continuous (f i)
  ne : f ≠ 0
  inv : LeftInv f
  wl : ∃ M, WL2 B.D M f
  eig : ∀ x, PositivityTheory.Rg.BcB.E.conv B.D.μ (t x).Φ f = s x • f
def Realised {B : Block E} {Γ : Type} (t : Γ → PT B) (a₀ : Γ) (g : ℕ → B.Hb) (s : Γ → ℂ) : Prop :=
  ∃ (sk : ℕ → Γ → ℂ) (f : ℕ → B.I → H E B.a B.b → ℂ), (∀ x, Tendsto (fun k => sk k x) atTop (𝓝 (s x))) ∧
    ∀ k, sk k a₀ ≠ 0 ∧ Eig t (sk k) (f k) ∧ OrthTo B g (f k)
structure Cmb (B : Block E) : Type 1 where
  J : Type
  s : Finset J
  c : J → ℂ
  t : J → PT B
namespace Cmb
variable {B : Block E} (C : Cmb B)
def Φ : Matrix B.I B.I (H E B.a B.b → ℂ) := ∑ j ∈ C.s, C.c j • (C.t j).Φ
def op : B.Hb →L[ℂ] B.Hb := ∑ j ∈ C.s, C.c j • (C.t j).op
def val (χa : InfinitePlace E → Inf B.a) (χb : InfinitePlace E → Inf B.b) : ℂ := ∑ j ∈ C.s, C.c j * (C.t j).val χa χb
def Ok (ψ : Matrix B.κ B.κ (Hf E B.a B.b → ℂ)) (R : ℝ) : Prop :=
  ∀ j ∈ C.s, (C.t j).Ok ∧ (C.t j).ψ = ψ ∧ (C.t j).T ≤ R ∧ (C.t j).r ≤ R
end Cmb
def Rep (B : Block E) (χa : InfinitePlace E → Inf B.a) (χb : InfinitePlace E → Inf B.b)
    (ψ : Matrix B.κ B.κ (Hf E B.a B.b → ℂ)) (v : ℂ) (R : ℝ) (U : B.Hb →L[ℂ] B.Hb) : Prop :=
  ∃ C : Cmb B, C.Ok ψ R ∧ C.val χa χb = v ∧ C.op = U
def Ml (l : InfinitePlace E → DomWeight n) : Mods E n := fun v => lefE n (l v).w
def Tl (l : InfinitePlace E → DomWeight n) : Ops (Ml l) := fun v => lefT n (l v).w
def chi (l : InfinitePlace E → DomWeight n) : InfinitePlace E → Inf n := fun v => infOf (l v).w
structure Ar (l₁ : InfinitePlace E → DomWeight a) (l₂ : InfinitePlace E → DomWeight b) (D : Dom E a b) where
  μa : Measure (G a)
  μb : Measure (G b)
  ν : Measure (Hf E a b)
  ha : μa.IsHaarMeasure
  hb : μb.IsHaarMeasure
  hν : ν.IsHaarMeasure
  hν' : ν.IsMulRightInvariant
  compat : Compat D μa μb ν
  c : ℝ
  c_nonneg : 0 ≤ c
  ca : ∀ g h : GA E a, logSize (g * h) ≤ logSize g + logSize h + c
  cb : ∀ g h : GA E b, logSize (g * h) ≤ logSize g + logSize h + c
  bump : ℝ → ℝ
  T : ℝ
  T_nonneg : 0 ≤ T
  isBump : IsBump bump T
  ka : List (Bool × ℕ) → Kers (Ml l₁)
  kb : List (Bool × ℕ) → Kers (Ml l₂)
  kera : ∀ w v, IsKer μa (Ml l₁ v) w bump (ka w v)
  kerb : ∀ w v, IsKer μb (Ml l₂ v) w bump (kb w v)
  one : (∏ v, coshT bump (cas (chi l₁ v))) * ∏ v, coshT bump (cas (chi l₂ v)) = 1
structure Lv (a b : ℕ) (Z : Finset (Pl E)) where
  L₁ : ∀ w : Pl E, Subgroup (GLw a w)
  L₂ : ∀ w : Pl E, Subgroup (GLw b w)
  open₁ : ∀ w, IsOpen (L₁ w : Set (GLw a w))
  open₂ : ∀ w, IsOpen (L₂ w : Set (GLw b w))
  le₁ : ∀ w, L₁ w ≤ KGL w a
  le₂ : ∀ w, L₂ w ≤ KGL w b
  off : ∀ w ∉ Z, L₁ w = KGL w a ∧ L₂ w = KGL w b
def Lv.ln {Z : Finset (Pl E)} (L : Lv a b Z) (w : Pl E) : LF a b w :=
  (((L.L₁ w).prod (L.L₂ w) : Subgroup _) : Set (GLw a w × GLw b w)).indicator
    fun _ => ((((L.L₁ w).prod (L.L₂ w)).relIndex (K2 a b w) : ℕ) : ℂ)
def Lv.Fix {Z : Finset (Pl E)} (L : Lv a b Z) (φ : ∀ w : Pl E, LF a b w) : Prop :=
  ∀ w ∈ Z, IsHecke ((L.L₁ w).prod (L.L₂ w)) (φ w)
def Kg (S : Set (Pl E)) (L : ∀ w : Pl E, Subgroup (GLw n w)) : Subgroup (GL (Fin n) (Af E)) :=
  ⨅ w ∈ S, (L w).comap (GeneralLinearGroup.map (pLoc E w)) ⊓
    if IsSplitAt w then (L w).comap ((GeneralLinearGroup.map (pLoc E w)).comp (thF E n)) else ⊤
abbrev Gam (a b : ℕ) (S : Set (Pl E)) (Z : Finset (Pl E)) : Type :=
  Unit ⊕ (InfinitePlace E × Bool × ℕ × Bool) ⊕ ({w : Pl E // w ∈ S ∧ w ∉ Z} × (Fin (a + 1) × Fin (b + 1)) × Bool) ⊕ Unit
def Gam.arch {S : Set (Pl E)} {Z : Finset (Pl E)} : Gam a b S Z → Prop
  | .inl _ => True
  | .inr (.inl _) => True
  | .inr (.inr _) => False
namespace Ar
variable {l₁ : InfinitePlace E → DomWeight a} {l₂ : InfinitePlace E → DomWeight b} {D : Dom E a b} (A : Ar l₁ l₂ D)
abbrev blk : Block E :=
  ⟨a, b, D, Ml l₁, Ml l₂, Unit, A.μa, A.μb, A.ν, A.ha, A.hb, A.hν, A.hν', A.compat, A.c, A.c_nonneg, A.ca, A.cb⟩
def valW {m : ℕ} (w : List (Bool × ℕ)) (χ : Inf m) : ℂ := zVal w χ * coshT A.bump (cas χ)
def pt (wa wb : InfinitePlace E → List (Bool × ℕ)) (ψ : Matrix Unit Unit (Hf E a b → ℂ)) : PT A.blk :=
  ⟨fun v => A.ka (wa v) v, fun v => A.kb (wb v) v, fun v => A.valW (wa v), fun v => A.valW (wb v), A.T, ψ,
    PositivityTheory.Rg.BcB.F.sizeOf ψ⟩
def ptB (ψ : Matrix Unit Unit (Hf E a b → ℂ)) : PT A.blk := A.pt (fun _ => []) (fun _ => []) ψ
def ff (S : Set (Pl E)) (φ₁ φ₂ : ∀ w : Pl E, LF a b w) : Matrix Unit Unit (Hf E a b → ℂ) :=
  fun _ _ h => A.blk.vol⁻¹ * finFn S φ₁ φ₂ h
variable (S : Set (Pl E)) {Z : Finset (Pl E)} (L : Lv a b Z)
def fx (T : Finset (Pl E)) (φ : ∀ w : Pl E, LF a b w) (e₁ e₂ : Pl E → Ex (Fin (a + 1) × Fin (b + 1))) :
    Matrix Unit Unit (Hf E a b → ℂ) := A.ff S (intersection_update_fsHerm_neg_one Z T φ e₁) (intersection_update_fsHerm_neg_one Z T L.ln e₂)
def hk (T : Finset (Pl E)) (e₁ e₂ : Pl E → Ex (Fin (a + 1) × Fin (b + 1))) : Matrix Unit Unit (Hf E a b → ℂ) :=
  A.fx S L T L.ln e₁ e₂
def idm : Matrix Unit Unit (Hf E a b → ℂ) := A.ff S L.ln L.ln
def hk1 (w : Pl E) (p : Fin (a + 1) × Fin (b + 1)) (side : Bool) : Matrix Unit Unit (Hf E a b → ℂ) :=
  A.hk S L {w} (fun _ => if side then .one else .gen p) (fun _ => if side then .gen p else .one)
def gen (T : Finset (Pl E)) (e₁ e₂ : Pl E → Ex (Fin (a + 1) × Fin (b + 1))) : Gam a b S Z → PT A.blk
  | .inl _ => A.ptB (A.idm S L)
  | .inr (.inl x) => A.pt (fun v => if v = x.1 ∧ x.2.2.2 = false then [(x.2.1, x.2.2.1)] else [])
      (fun v => if v = x.1 ∧ x.2.2.2 = true then [(x.2.1, x.2.2.1)] else []) (A.idm S L)
  | .inr (.inr (.inl x)) => A.ptB (A.hk1 S L x.1.1 x.2.1 x.2.2)
  | .inr (.inr (.inr _)) => A.ptB (A.hk S L T e₁ e₂)
def tw (_ : Ar l₁ l₂ D) : Matrix (Io (Ml l₁) (Ml l₂) Unit) (Io (Ml l₁) (Ml l₂) Unit) ℂ := opM (Tl l₁) (Tl l₂) 1
end Ar
def LevelF {ι : Type} (K₁ : Subgroup (GL (Fin a) (Af E))) (K₂ : Subgroup (GL (Fin b) (Af E))) (f : ι → H E a b → ℂ) : Prop :=
  ∀ i, ∀ u₁ ∈ K₁, ∀ u₂ ∈ K₂, ∀ x, f i (x * (finGL E a u₁, finGL E b u₂)) = f i x
def SmSlices {ι : Type} (f : ι → H E a b → ℂ) : Prop :=
  (∀ i m₂, ∃ φ : Sm E a, φ.1 = fun x => f i (x, m₂)) ∧ ∀ i m₁, ∃ φ : Sm E b, φ.1 = fun x => f i (m₁, x)
def Sees (B : Block E) (g : ℕ → B.Hb) (X : Set (CuspSub E B.a)) (K : Subgroup (GL (Fin B.a) (Af E)))
    (W : Submodule ℂ (Kinf E B.a → ℂ)) : Prop :=
  ∀ f : B.I → H E B.a B.b → ℂ, OrthTo B g f → ∀ i m₂, ∀ φ : Sm E B.a, (φ.1 = fun x => f i (x, m₂)) → φ ≠ 0 → TypeB K W φ →
    ∀ π ∈ X, ∀ ψ ∈ π.V, ∀ z : ℂ, ¬ ∀ y, φ.1 y = ψ.1 y * Complex.exp (z * logAbs y.val.det)
end UpperTheory.Zero.ConvolutionTheory.EB


