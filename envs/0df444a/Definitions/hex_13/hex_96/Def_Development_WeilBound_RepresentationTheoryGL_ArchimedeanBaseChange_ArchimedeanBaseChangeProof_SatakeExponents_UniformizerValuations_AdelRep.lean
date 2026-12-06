-- Prove2me | Definitions.hex_13.hex_96.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelRep
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelRep
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T02:49:33.061238+00:00
-- url     : https://prove2.me/theorems/1396d0e7-f584-57fc-b45e-3e023aae4b73
-- title:
--   Adel Rep
-- statement:
--   Definitions and structural lemmas for Adel Rep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/AdelRep.lean

import Definitions.hex_21.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_GlobalTheory
import Definitions.hex_d3.hex_b1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LeviOf
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_8f.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotIntegralZero
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_1e.hex_cc.Thm_GlobalTheory_ClassParam_Intw_mul
import Theorems.hex_5b.hex_f1.Thm_GlobalTheory_ClassParam_Iso_mul
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr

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
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.BCT PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open PositivityTheory.Rg.BcN.F2 (mconv)
open scoped Classical
namespace PositivityTheory.Rg.BcB.F
attribute [local instance] borelG borelF borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
abbrev LF (a b : ℕ) (w : Pl E) : Type := GLw a w × GLw b w → ℂ
def lfStar {w : Pl E} (f : LF a b w) : LF a b w := fun y => starRingEnd ℂ (f y⁻¹)
structure LM (κ : Pl E → Type) (a b : ℕ) where
  m : ∀ w, κ w → κ w → LF a b w
  s : ∀ w : Pl E, LF a b w
  t : ∀ w : Pl E, LF a b w
namespace LM
variable {κ : Pl E → Type} [∀ w, Fintype (κ w)] (P : Finset (Pl E))
def ent (L : LM κ a b) (x y : ∀ w : P, κ w) (w : Pl E) : LF a b w := if h : w ∈ P then L.m w (x ⟨w, h⟩) (y ⟨w, h⟩) else L.s w
def Ok (L : LM κ a b) : Prop := (∀ x y, IsTestP (L.ent P x y)) ∧ IsTestP L.t
def mul (L L' : LM κ a b) : LM κ a b :=
  ⟨fun w x y => ∑ z, mconv (L.m w x z) (L'.m w z y), fun w => mconv (L.s w) (L'.s w), fun w => mconv (L.t w) (L'.t w)⟩
def adj (L : LM κ a b) : LM κ a b := ⟨fun w x y => lfStar (L.m w y x), fun w => lfStar (L.s w), fun w => lfStar (L.t w)⟩
def tr (L : LM κ a b) (N : ∀ w, κ w → κ w → ℂ) (w : Pl E) : LF a b w :=
  if w ∈ P then ∑ x, ∑ y, N w y x • L.m w x y else L.s w
end LM
def Block.vol (B : Block E) : ℂ := (B.ν.real ((Kf E B.a).prod (Kf E B.b) : Subgroup (Hf E B.a B.b)) : ℝ)
section
variable {κ : Pl E → Type} [∀ w, Fintype (κ w)] (S : Set (Pl E)) (P : Finset (Pl E)) (B : Block E) (e : B.κ ≃ ∀ w : P, κ w)
def fm (L : LM κ B.a B.b) : Matrix B.κ B.κ (Hf E B.a B.b → ℂ) := fun x y h => B.vol⁻¹ * finFn S (L.ent P (e x) (e y)) L.t h
def tenN (N : ∀ w, κ w → κ w → ℂ) : Matrix B.κ B.κ ℂ := fun x y => ∏ w : P, N w (e x w) (e y w)
end
def rt {κ : Type} (u₁ : GL (Fin a) E) (u₂ : GL (Fin b) E) (ψ : Matrix κ κ (Hf E a b → ℂ)) : Matrix κ κ (Hf E a b → ℂ) :=
  fun x y h => ψ x y (h * (ratF E a u₁, ratF E b u₂)⁻¹)
def PT.arch {B : Block E} (t : PT B) (Ta : Ops B.Ma) (Tb : Ops B.Mb) (v : InfinitePlace E) (y : G B.a × G B.b) : ℂ :=
  phiOf (B.Ma v) (Ta v) (t.ka v) y.1 * phiOf (B.Mb v) (Tb v) (t.kb v) y.2
def IntHint : Prop := ∀ (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [MeasurableSpace Γ] [BorelSpace Γ]
  (ν : Measure Γ) [ν.IsHaarMeasure] (K U : Subgroup Γ) (f : Γ → ℂ), IsOpen (K : Set Γ) → IsCompact (K : Set Γ) →
  IsOpen (U : Set Γ) → HasCompactSupport f → (∀ u ∈ U, ∀ x, f (x * u) = f x) → ν.IsMulRightInvariant →
  ∫ x, f x ∂ν = (ν.real K : ℂ) * hint K f
def HintProd : Prop := ∀ (ι Γ : Type) [Group Γ] (Hl : ι → Type) [∀ i, Group (Hl i)] [∀ i, TopologicalSpace (Hl i)]
  [∀ i, IsTopologicalGroup (Hl i)] (p : ∀ i, Γ →* Hl i) (K : Subgroup Γ) (KH U : ∀ i, Subgroup (Hl i)) (f : ∀ i, Hl i → ℂ),
  (∀ x y : Γ, (∀ i, p i x = p i y) → x = y) → (∀ y : ∀ i, Hl i, (∀ᶠ i in cofinite, y i ∈ KH i) → ∃ x : Γ, ∀ i, p i x = y i) →
  (∀ x : Γ, ∀ᶠ i in cofinite, p i x ∈ KH i) → (∀ x : Γ, x ∈ K ↔ ∀ i, p i x ∈ KH i) →
  (∀ i, IsCompact (KH i : Set (Hl i)) ∧ IsOpen (KH i : Set (Hl i)) ∧ IsOpen (U i : Set (Hl i)) ∧ HasCompactSupport (f i) ∧
    ∀ u ∈ U i, ∀ x, f i (x * u) = f i x) →
  (∀ᶠ i in cofinite, f i = (KH i : Set (Hl i)).indicator 1) →
  hint K (fun x => ∏ᶠ i, f i (p i x)) = ∏ᶠ i, hint (KH i) (f i)
abbrev Slot (S : Set (Pl E)) : Type := {w // w ∈ S} ⊕ {w // w ∈ S ∧ IsSplitAt w}
def Slot.pl {S : Set (Pl E)} : Slot S → Pl E := Sum.elim Subtype.val Subtype.val
def Slot.cp {S : Set (Pl E)} (a b : ℕ) : ∀ i : Slot S, Gf E a b → GLw a i.pl × GLw b i.pl
  | .inl w => atW w.1
  | .inr w => fun y => atW w.1 (thP E a b y)
def Slots : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) (S : Set (Pl E)), IsSection S →
  (∀ (i : Slot S) x y, i.cp a b (x * y) = i.cp a b x * i.cp a b y) ∧ (∀ i : Slot S, Continuous (i.cp a b)) ∧
  (∀ x y : Gf E a b, (∀ i : Slot S, i.cp a b x = i.cp a b y) → x = y) ∧
  (∀ y : ∀ i : Slot S, GLw a i.pl × GLw b i.pl, (∀ᶠ i in cofinite, y i ∈ K2 a b i.pl) → ∃ x, ∀ i : Slot S, i.cp a b x = y i) ∧
  (∀ x, ∀ᶠ i : Slot S in cofinite, i.cp a b x ∈ K2 a b i.pl) ∧
  (∀ x, x ∈ (Kf E a).prod (Kf E b) ↔ ∀ i : Slot S, i.cp a b x ∈ K2 a b i.pl) ∧
  ∀ C : ∀ i : Slot S, Set (GLw a i.pl × GLw b i.pl), (∀ i, IsCompact (C i)) → (∀ᶠ i in cofinite, C i = K2 a b i.pl) →
    IsCompact {x : Gf E a b | ∀ i : Slot S, i.cp a b x ∈ C i}
def FinConv : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (B : Block E) (S : Set (Pl E)), IsSection S →
  B.vol ≠ 0 ∧ ∀ φ₁ φ₂ : ∀ w : Pl E, LF B.a B.b w, IsTestP φ₁ → IsTestP φ₂ →
    HasCompactSupport (finFn S φ₁ φ₂) ∧
    (∃ U : Subgroup (Hf E B.a B.b), IsOpen (U : Set (Hf E B.a B.b)) ∧
      ∀ u ∈ U, ∀ h, finFn S φ₁ φ₂ (u * h) = finFn S φ₁ φ₂ h ∧ finFn S φ₁ φ₂ (h * u) = finFn S φ₁ φ₂ h) ∧
    ∀ φ₁' φ₂' : ∀ w : Pl E, LF B.a B.b w, IsTestP φ₁' → IsTestP φ₂' →
      IsTestP (fun w => mconv (φ₁ w) (φ₁' w)) ∧ IsTestP (fun w => mconv (φ₂ w) (φ₂' w)) ∧
      ∀ g, ∫ h, finFn S φ₁ φ₂ h * finFn S φ₁' φ₂' (h⁻¹ * g) ∂B.ν =
        B.vol * finFn S (fun w => mconv (φ₁ w) (φ₁' w)) (fun w => mconv (φ₂ w) (φ₂' w)) g
def FmAlg : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (κ : Pl E → Type) [∀ w, Fintype (κ w)] (S : Set (Pl E))
  (P : Finset (Pl E)) (B : Block E) (e : B.κ ≃ ∀ w : P, κ w), IsSection S → (↑P : Set (Pl E)) ⊆ S →
  ∀ L L' : LM κ B.a B.b, L.Ok P → L'.Ok P →
    IsFinM (fm S P B e L) ∧ (L.mul L').Ok P ∧ mulF B.ν (fm S P B e L) (fm S P B e L') = fm S P B e (L.mul L') ∧
      L.adj.Ok P ∧ adjF (fm S P B e L) = fm S P B e L.adj
def FmTr : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (κ : Pl E → Type) [∀ w, Fintype (κ w)] (S : Set (Pl E))
  (P : Finset (Pl E)) (B : Block E) (e : B.κ ≃ ∀ w : P, κ w), (↑P : Set (Pl E)) ⊆ S → (∀ w ∈ P, Nonempty (κ w)) →
  ∀ (L : LM κ B.a B.b) (N : ∀ w, κ w → κ w → ℂ), L.Ok P → IsTestP (L.tr P N) ∧
    ∀ h, ∑ x, ∑ y, fm S P B e L x y h * tenN P B e N y x = B.vol⁻¹ * finFn S (L.tr P N) L.t h
def RtAlg : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (B : Block E) (u₁ : GL (Fin B.a) E) (u₂ : GL (Fin B.b) E),
  (∀ ψ ψ' : Matrix B.κ B.κ (Hf E B.a B.b → ℂ), mulF B.ν ψ (rt u₁ u₂ ψ') = rt u₁ u₂ (mulF B.ν ψ ψ')) ∧
  (∀ t : PT B, t.Ok → ∃ r, PT.Ok { t with ψ := rt u₁ u₂ t.ψ, r := r }) ∧
  ∀ ψ : Matrix B.κ B.κ (Hf E B.a B.b → ℂ), IsFinM ψ → ∃ r, 0 ≤ r ∧
    ∀ x y h, ψ x y h ≠ 0 → logSize (finGL E B.a h.1) ≤ r ∧ logSize (finGL E B.b h.2) ≤ r
def lmWd {κ : Pl E → Type} [∀ w, Fintype (κ w)] {B : Block E} (Lo : PT B → LM κ B.a B.b) (w : List (BGen B))
    (L₀ : LM κ B.a B.b) : LM κ B.a B.b := w.foldr (fun g L => Sum.elim (fun _ => L) (fun s => (Lo s).mul L) g) L₀
def AdelRep : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (κ : Pl E → Type) [∀ w, Fintype (κ w)] (S : Set (Pl E))
  (P : Finset (Pl E)) (B : Block E) (e : B.κ ≃ ∀ w : P, κ w), IsSection S → (↑P : Set (Pl E)) ⊆ S → (∀ w ∈ P, Nonempty (κ w)) →
  ∀ (u₁ : GL (Fin B.a) E) (u₂ : GL (Fin B.b) E) (Ta : Ops B.Ma) (Tb : Ops B.Mb) (N : ∀ w, κ w → κ w → ℂ)
    (Lo : PT B → LM κ B.a B.b) (w : List (BGen B)) (t₀ : PT B) (L₀ : LM κ B.a B.b),
    (∀ s, Sum.inr s ∈ w → (Lo s).Ok P ∧ s.ψ = fm S P B e (Lo s)) → L₀.Ok P → t₀.ψ = rt u₁ u₂ (fm S P B e L₀) →
    (lmWd Lo w L₀).Ok P ∧ (BGen.wd w t₀).ψ = rt u₁ u₂ (fm S P B e (lmWd Lo w L₀)) ∧
      trM (BGen.wd w t₀).Φ (opM Ta Tb (tenN P B e N)) =
        B.vol⁻¹ • adel S u₁ u₂ ((BGen.wd w t₀).arch Ta Tb) ((lmWd Lo w L₀).tr P N) (lmWd Lo w L₀).t
def VCAll (B : Block E) (Ta : Ops B.Ma) (Tb : Ops B.Mb) : Prop :=
  (∀ v k val T, IsMult B.μa (B.Ma v) k val T → VeryCusp (phiOf (B.Ma v) (Ta v) k)) ∧
    ∀ v k val T, IsMult B.μb (B.Mb v) k val T → VeryCusp (phiOf (B.Mb v) (Tb v) k)
def RegOf : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) (S : Set (Pl E)) (u₁ : GL (Fin a) E)
  (u₂ : GL (Fin b) E), IsTransl u₁ → IsTransl u₂ → ∀ φ₁ φ₂ : ∀ w : Pl E, LF a b w, IsTestP φ₁ → IsTestP φ₂ →
  (∃ w ∈ S, ¬ IsSplitAt w ∧ RegAt2 a b w (φ₁ w)) →
  (∀ d x h₂, finFn S φ₁ φ₂ ((gFin (PositivityTheory.Rg.Tf.Loc.twConj (thetaA E a) x (ratGL E a d)), h₂) * (ratF E a u₁, ratF E b u₂)⁻¹) ≠ 0 →
    IsRegD d) ∧
  ∀ d x h₁, finFn S φ₁ φ₂ ((h₁, gFin (PositivityTheory.Rg.Tf.Loc.twConj (thetaA E b) x (ratGL E b d))) * (ratF E a u₁, ratF E b u₂)⁻¹) ≠ 0 →
    IsRegD d
def PTTest : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (B : Block E), ∃ c : ℝ, 0 ≤ c ∧
  ∀ (κ : Pl E → Type) [∀ w, Fintype (κ w)] (S : Set (Pl E)) (P : Finset (Pl E)) (e : B.κ ≃ ∀ w : P, κ w), IsSection S →
  (↑P : Set (Pl E)) ⊆ S → (∀ w ∈ P, Nonempty (κ w)) → ∀ (u₁ : GL (Fin B.a) E) (u₂ : GL (Fin B.b) E), IsTransl u₁ → IsTransl u₂ →
  ∀ (Ta : Ops B.Ma) (Tb : Ops B.Mb) (N : ∀ w, κ w → κ w → ℂ) (t : PT B) (L : LM κ B.a B.b), VCAll B Ta Tb → t.Ok → L.Ok P →
    t.ψ = rt u₁ u₂ (fm S P B e L) → (∃ w ∈ S, ¬ IsSplitAt w ∧ RegAt2 B.a B.b w (L.tr P N w)) →
    D4.IsTest2J (trM t.Φ (opM Ta Tb (tenN P B e N))) (c * (1 + t.T) + t.r)
def EllLin : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [Nontrivial (InfinitePlace E)] (a b : ℕ)
  [MeasurableSpace (GA E a)] [BorelSpace (GA E a)] [MeasurableSpace (GA E b)] [BorelSpace (GA E b)]
  (μ₁ : Measure (GA E a)) [μ₁.IsHaarMeasure] (μ₂ : Measure (GA E b)) [μ₂.IsHaarMeasure] (J : Type) (s : Finset J) (c : J → ℂ)
  (φ : J → GA E a × GA E b → ℂ) (r : ℝ), 0 ≤ r → (∀ j ∈ s, D4.IsTest2J (φ j) r) →
    ellSum2 μ₁ μ₂ (∑ j ∈ s, c j • φ j) = ∑ j ∈ s, c j * ellSum2 μ₁ μ₂ (φ j)
def GrowthAt (B : Block E) [MeasurableSpace (GA E B.a)] [MeasurableSpace (GA E B.b)] (μ₁ : Measure (GA E B.a))
    (μ₂ : Measure (GA E B.b)) : Prop :=
  ∀ (Φ₁ Φ₂ : Matrix B.I B.I (H E B.a B.b → ℂ)) (T₁ T₂ : B.Hb →L[ℂ] B.Hb) (M : Matrix B.I B.I ℂ) (r₀ r₁ : ℝ), IsTestM Φ₁ →
    IsTestM Φ₂ → IsROp B.D Φ₁ T₁ → IsROp B.D Φ₂ T₂ → 0 ≤ r₀ → 0 ≤ r₁ → ∃ (C : ℝ) (N : ℕ), ∀ (k : ℕ) (U : B.Hb →L[ℂ] B.Hb)
      (Φ : Matrix B.I B.I (H E B.a B.b → ℂ)), IsTestM Φ → IsROp B.D Φ (T₁ * U * T₂) →
      D4.IsTest2J (trM Φ M) (r₀ + k * r₁) → ‖ellSum2 μ₁ μ₂ (trM Φ M)‖ ≤ C * (1 + k) ^ N * ‖U‖
def BlockEllipticGrowth : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [Nontrivial (InfinitePlace E)] (B : Block E)
  [MeasurableSpace (GA E B.a)] [BorelSpace (GA E B.a)] [MeasurableSpace (GA E B.b)] [BorelSpace (GA E B.b)]
  (μ₁ : Measure (GA E B.a)) [μ₁.IsHaarMeasure] (μ₂ : Measure (GA E B.b)) [μ₂.IsHaarMeasure], GrowthAt B μ₁ μ₂ →
  ∀ (M : Matrix B.I B.I ℂ) (t₁ t₂ : PT B) (J : Type) [Fintype J] (c : J → ℂ) (w : J → List (BGen B)) (c₀ : ℝ), 0 ≤ c₀ →
    t₁.Ok → t₂.Ok → (∀ j, ∀ g ∈ w j, g.Ok) →
    ∃ (C : ℝ) (N : ℕ), ∀ k : ℕ,
      (∀ f : Fin k → J, ∀ t, t = BGen.wd (Sum.inr t₁ :: (List.ofFn fun i => w (f i)).flatten) t₂ →
        D4.IsTest2J (trM t.Φ M) (c₀ * (1 + t.T) + t.r)) →
      ‖∑ f : Fin k → J, (∏ i, c (f i)) * BGen.sc (List.ofFn fun i => w (f i)).flatten *
          ellSum2 μ₁ μ₂ (trM (BGen.wd (Sum.inr t₁ :: (List.ofFn fun i => w (f i)).flatten) t₂).Φ M)‖ ≤
        C * (1 + k) ^ N * ‖(∑ j, c j • ((w j).map BGen.op).prod) ^ k‖
end PositivityTheory.Rg.BcB.F
end


