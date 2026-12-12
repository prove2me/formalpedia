-- Prove2me | Definitions.hex_87.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_StepsNonvacuous
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_StepsNonvacuous
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T05:12:03.948005+00:00
-- url     : https://prove2.me/theorems/87c26254-d475-5e13-b8b8-be50f8c3c5f8
-- title:
--   Steps Nonvacuous
-- statement:
--   Definitions and structural lemmas for Steps Nonvacuous, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/StepsNonvacuous.lean

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_4a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GaussManinPeriods_87e8c78d9b49c53c
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_51.hex_44.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_diag
import Theorems.hex_a3.hex_1d.Thm_GlobalTheory_AffineThickening_Lifts_sub
import Theorems.hex_ca.hex_1e.Thm_GlobalTheory_AffineThickening_Lifts_zero
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_79.hex_f6.Thm_GlobalTheory_ArcPull_IsFibreIso_zero
import Theorems.hex_84.hex_38.Thm_GlobalTheory_CompRat_Acts_corr
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_HasQExpansion_sub
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_13.hex_3c.Thm_GlobalTheory_KS_IsCob_sub
import Theorems.hex_7d.hex_8f.Thm_GlobalTheory_KS_Sym_Der_sub
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_PullInt_alg
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_97.hex_0c.Thm_GlobalTheory_RigidGeneric_Agr_zero
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_1b.hex_c4.Thm_GlobalTheory_SimilUnit_IsVal_pull
import Theorems.hex_9c.hex_57.Thm_GlobalTheory_SymLin_Rep_zero
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_4a.hex_18.Thm_GlobalTheory_ThetaMul_alg
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_f1.hex_2d.Thm_GlobalTheory_TorsionUnique_HasDeg_sub
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_88.hex_2e.Thm_GlobalTheory_TripleProd_LocZero_sub
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_03.hex_15.Thm_GlobalTheory_UU_SymSec_alg
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_75.hex_4b.Thm_GlobalTheory_WCub_alg
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_9c.hex_e8.Thm_GlobalTheory_ZH_TwSec_IsProd_sub
import Theorems.hex_e5.hex_45.Thm_ReciprocityTheory_AnForm_R_JacobianCriterionAlt_taylor
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_ce.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_sub
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
import Theorems.hex_1e.hex_ff.Thm_ReciprocityTheory_L2DbarEstimates_WeakAdj_sub
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_f1.hex_03.Thm_ReciprocityTheory_L2DbarEstimates_Y_zero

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.PeriodFamily
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (IsDefSum iterD defCoord polydisc)
open scoped Classical Topology
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.LatJet.An
abbrev jet {I : Type} [Fintype I] {n : ℕ} (J : JetRing ℂ I n) (f : (I → ℂ) → ℂ) : J.B := taylor (n + 1) J.t f
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I] {𝔠 : FracId (FR E)} {φ : I → E →+* ℂ} {L : Set E} {n : ℕ}
  {T : CxPt 𝔠 φ L} {J : JetRing ℂ I n}
structure Germ (Y : Family J T.X T.δ T.low) : Type 1 where

  B : Type
  [cr : CommRing B]
  [alg : Algebra ℂ B]
  smooth : Algebra.Smooth ℂ B

  X : Obj (FR E) 𝔠 (Sp B)

  δ : X.DetGen

  j : B →ₐ[ℂ] J.B

  q : Y.X'.A.left ⟶ X.A.left
  pull : Y.X'.IsPullBy X (spMap (j : B →+* J.B)) q

  δ'' : Y.X'.DetGen
  corr : Obj.DetCorr (j : B →+* J.B) q δ.1 δ''.1

  e : J.B
  he : Y.δ'.1 = e • δ''.1

  U : Set (I → ℂ)
  isOpen : IsOpen U
  zero : 0 ∈ U

  y : (I → ℂ) → (B →ₐ[ℂ] ℂ)
  hol : ∀ b, DifferentiableOn ℂ (fun z ↦ y z b) U
  jet_eq : ∀ b, j b = jet J fun z ↦ y z b
attribute [instance] Germ.cr Germ.alg
structure Coord (ε : ℤˣ) {Y : Family J T.X T.δ T.low} (G : Germ Y) : Type 1 where

  V : Set (I → ℂ)
  isOpen : IsOpen V
  zero : 0 ∈ V
  sub : V ⊆ G.U

  X : (I → ℂ) → Obj (FR E) 𝔠 (Sp ℂ)

  q : ∀ z, (X z).A.left ⟶ G.X.A.left
  pull : ∀ z, (X z).IsPullBy G.X (spMap (G.y z : G.B →+* ℂ)) (q z)
  mor : ∀ z, GrpMor (dp0 G.B) (𝟙 _) G.X.A (dp0 ℂ) (𝟙 _) (X z).A (G.y z : G.B →+* ℂ) (spMap (G.y z : G.B →+* ℂ)) (q z)

  δ : ∀ z, (X z).DetGen
  corr : ∀ z, Obj.DetCorr (G.y z : G.B →+* ℂ) (q z) G.δ.1 (δ z).1

  ζ : (I → ℂ) → I → ℂ
  ζ_hol : DifferentiableOn ℂ ζ V
  ζ_zero : ζ 0 = 0
  ζ_mem : ∀ z ∈ V, ζ z ∈ polydisc I

  U : ∀ z ∈ V, Unif φ L (ζ z) (X z)
  e_eq : ∀ z hz, (U z hz).e = T.U.e

  C : (I → ℂ) → ℂ
  det : ∀ z hz, (U z hz).IsDet (δ z).1 (C z)

  P₀ : T.U.u.Λ →+ HdR T.X.A
  per : IsPeriodMap ε T.U.u P₀

  P : ∀ z, T.U.u.Λ →+ HdR (X z).A
  lie : ∀ z hz (x : T.U.u.Λ), ∃ v, IsLieImage (P z x) v ∧
    (U z hz).u.IsDiff (fun a ↦ x.1 a + ζ z (T.U.e a) * starRingEnd ℂ (x.1 a)) v
  P_hol : ∀ x (c : primDR G.X.A), DifferentiableOn ℂ (fun z ↦ P z x ((mor z).pull c)) V
  horiz : ∀ (m' : GrpMor (dp0 G.B) (𝟙 _) G.X.A (dp0 J.B) (𝟙 _) Y.X'.A (G.j : G.B →+* J.B) (spMap (G.j : G.B →+* J.B)) G.q)
    (x : T.U.u.Λ) (d : Crys J.κ (spMap J.π) T.X.A), Y.mor.Corr (P₀ x) d → ∀ c : primDR G.X.A,
    crysToDR J.κ Y.pull.grp d (m'.pull c) = jet J fun z ↦ P z x ((mor z).pull c)
def AllFam (Q : ∀ (E : Type) [Field E] [NumberField E] (I : Type) [Fintype I] (𝔠 : FracId (FR E)) (φ : I → E →+* ℂ) (L : Set E) (n : ℕ)
    (T : CxPt 𝔠 φ L) (J : JetRing ℂ I n), Family J T.X T.δ T.low → Prop) : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (I : Type) [Fintype I] (𝔠 : FracId (FR E)) (φ : I → E →+* ℂ)
    (c : Ideal (OF E)) (y : (Af E)ˣ), IsCMType φ → c ≠ ⊥ → ∀ (n : ℕ) (T : CxPt 𝔠 φ (lattice c y)) (J : JetRing ℂ I n)
    (Y : Family J T.X T.δ T.low), Q E I 𝔠 φ (lattice c y) n T J Y
def Chart : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (𝔠 : FracId F) (I : Type) [Fintype I] (n : ℕ) (J : JetRing ℂ I n)
    (X' : Obj F 𝔠 (Sp J.B)), ∃ (B : Type) (_ : CommRing B) (_ : Algebra ℂ B) (_ : Algebra.Smooth ℂ B) (X : Obj F 𝔠 (Sp B))
      (_ : X.DetGen) (j : B →ₐ[ℂ] J.B) (q : X'.A.left ⟶ X.A.left), X'.IsPullBy X (spMap (j : B →+* J.B)) q
def HolLift : Prop :=
  ∀ (B : Type) [CommRing B] [Algebra ℂ B] [Algebra.Smooth ℂ B] (I : Type) [Fintype I] (n : ℕ) (J : JetRing ℂ I n) (j : B →ₐ[ℂ] J.B),
    ∃ (U : Set (I → ℂ)) (y : (I → ℂ) → (B →ₐ[ℂ] ℂ)), IsOpen U ∧ 0 ∈ U ∧ (∀ b, DifferentiableOn ℂ (fun z ↦ y z b) U) ∧
      ∀ b, j b = jet J fun z ↦ y z b
def JetCalc : Prop :=
  ∀ (I : Type) [Fintype I] (n : ℕ) (J : JetRing ℂ I n),
    (∀ f, AnalyticAt ℂ f 0 → ∀ (ν : Idx I n) (u : List I), (∀ i, u.count i = ν.1 i) → J.b.repr (jet J f) ν = iterD u f 0) ∧
    (∀ f g, AnalyticAt ℂ f 0 → AnalyticAt ℂ g 0 → jet J (f * g) = jet J f * jet J g ∧ jet J (f + g) = jet J f + jet J g) ∧
    (∀ f g, f =ᶠ[𝓝 0] g → jet J f = jet J g) ∧ (∀ a : ℂ, jet J (fun _ ↦ a) = algebraMap ℂ J.B a) ∧
    (∀ i, jet J (fun z ↦ z i) = J.t i) ∧ (∀ i, J.π (J.t i) = 0) ∧ ∀ s : Fin (n + 1 + 1) → I, ∏ a, J.t (s a) = 0
def JetChain : Prop :=
  ∀ (I : Type) [Fintype I] (n : ℕ) (J : JetRing ℂ I n) (ζ : (I → ℂ) → I → ℂ) (a : I → ℂ) (g : (I → ℂ) → ℂ),
    AnalyticAt ℂ ζ 0 → ζ 0 = 0 → AnalyticAt ℂ g 0 → (∀ i, jet J (fun z ↦ ζ z i) = a i • J.t i) →
    ∀ (ν : Idx I n) (u : List I), (∀ i, u.count i = ν.1 i) → J.b.repr (jet J (g ∘ ζ)) ν = iterD u g 0 * ∏ i, a i ^ ν.1 i
def DiagFrame : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (𝔠 : FracId F) (X : Obj F 𝔠 (Sp ℂ)) (c : 𝔠.elt), IsTotPos (c : F) →
    ∀ (u : HolUnif X.A (X.diag c) (Module.finrank ℚ F)) (e : Fin (Module.finrank ℚ F) → (F →+* ℂ)), Function.Injective e →
      (∀ (a : 𝓞 F) w, u.ex (fun j ↦ e j (a : F) * w j) = u.ex w ≫ X.rm.act a) →
      ∃ (u' : HolUnif X.A (X.diag c) (Module.finrank ℚ F)) (h : Fin (Module.finrank ℚ F) → ℝ), u'.ex = u.ex ∧
        ∃ χ, u'.IsAH (Matrix.diagonal fun j ↦ (h j : ℂ)) χ
def GermEx : Prop := AllFam fun _ _ _ _ _ _ _ _ _ _ _ Y ↦ Nonempty (Germ Y)
def CoordEx : Prop := ∃ ε, AllFam fun _ _ _ _ _ _ _ _ _ _ _ Y ↦ ∀ G : Germ Y, Nonempty (Coord ε G)
def JetZeta : Prop := ∃ s : ℤˣ, ∀ ε : ℤˣ, AllFam fun _ _ _ _ _ _ _ _ _ T J Y ↦ ∀ (G : Germ Y) (K : Coord ε G) i,
  jet J (fun z ↦ K.ζ z i) = ((((s * ε : ℤˣ) : ℤ) : ℂ) * T.A i) • J.t i
def JetDet : Prop := ∀ ε : ℤˣ, AllFam fun _ _ _ _ _ _ _ _ _ T J Y ↦ ∀ (G : Germ Y) (K : Coord ε G),
  AnalyticAt ℂ K.C 0 ∧ G.e * jet J K.C = algebraMap ℂ J.B T.C
def Steps : Prop := Chart ∧ HolLift ∧ JetCalc ∧ JetChain ∧ DiagFrame ∧ GermEx ∧ CoordEx ∧ JetZeta ∧ JetDet
namespace Check
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport (IsLatOf)
end Check
end GlobalTheory.LatJet.An


