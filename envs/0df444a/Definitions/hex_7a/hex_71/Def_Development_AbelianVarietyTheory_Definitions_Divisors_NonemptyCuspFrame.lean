-- Prove2me | Definitions.hex_7a.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyCuspFrame
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyCuspFrame
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T19:55:06.803919+00:00
-- url     : https://prove2.me/theorems/7a710692-f777-59d2-9f4d-547a8d71b70d
-- title:
--   Nonempty Cusp Frame
-- statement:
--   Definitions and structural lemmas for Nonempty Cusp Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NonemptyCuspFrame.lean

import Mathlib
import Definitions.hex_a7.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BarCompSubsetClosure
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_21.hex_df.Thm_GlobalTheory_ArcTransport_IsTransport_equiv
import Theorems.hex_6b.hex_49.Thm_GlobalTheory_CompHS_Modif_bijective_pullOff
import Theorems.hex_09.hex_50.Thm_GlobalTheory_CompHS_WtPar_kap_add
import Theorems.hex_cb.hex_ff.Thm_GlobalTheory_CompHt_conj_comp_ne
import Theorems.hex_a6.hex_42.Thm_GlobalTheory_CompHt_exists_isFrame
import Theorems.hex_94.hex_26.Thm_GlobalTheory_CompHt_petOn_conj
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_8f.hex_e2.Thm_GlobalTheory_FlagTan_KSIso_injective
import Theorems.hex_97.hex_14.Thm_GlobalTheory_FlagTan_card_TIx
import Theorems.hex_2c.hex_92.Thm_GlobalTheory_FlagTan_isHalf_psiSet
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_cb.hex_59.Thm_GlobalTheory_MulSplit_IsG_equiv
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_3f.hex_71.Thm_ReciprocityTheory_GeometryOfNumbersTheory_exists_isFrame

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
namespace GlobalTheory.CompHS
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.CechPic GlobalTheory.TangentOrigin GlobalTheory.Vanishing GlobalTheory.Vanishing.H0 GlobalTheory.HermTools GlobalTheory.HilbertSamuel
open GlobalTheory.AllWt (Psi secZ exOf wtOf cuspOn latOn normOn petOn GoodOn suppOn LiesOn LiesOff)
open GlobalTheory.FlagMod (FlagCover FlagModel Frames frX ev)
open GlobalTheory.FlagTan (dimFlag psiSet TIx IsTanFrame)
open GlobalTheory.CompHt (hodgeWt uPrime)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
section Data
variable {Y : Model Xo c (RingHom.id c.F)} (X : FlagCover Y) (Z : Comp Xo c)
def tanOrd (Dw : Datum H) : Fin (dimFlag Dw) ≃ TIx Dw (psiSet H) := by
  classical exact (Fintype.equivFinOfCardEq (FlagTan.card_TIx (FlagTan.isHalf_psiSet H))).symm
variable {X Z} (M : Modif (str₀ X Z) (U₀ X Z) (dimFlag Dw))
abbrev toFlag : M.X ⟶ X.YY := M.σ ≫ inc₀ X Z
abbrev flagIdx (la : AllWt.Weight Dw) (k : X.F.J) : ((L₀ X Z la).pull M.σ).ι := ((common₀ X Z).pull M.σ).idx la k
open Classical in

def IsKS (ω : H0 M.str (LB.div M.K.bundle ((L₀ X Z (FlagTan.kap Dw)).pull M.σ)) M.off) : Prop :=
  ∀ (K : Type) [Field K] [Algebra c.F K] (P Q : FrPt Xo c K) (t : Ix Dw → Kˣ)
    (v : TIx Dw (psiSet H) → FrPt Xo c (DualNumber K)) (z : Sp K ⟶ M.X)
    (zv : TIx Dw (psiSet H) → (Sp (DualNumber K) ⟶ M.X)) (i : M.K.bundle.ι) (k : X.F.J) (O : M.X.Opens)
    (hO : O ≤ M.K.bundle.U i) (g : Fin (dimFlag Dw) → Γ(M.X, O)) (hz : ⊤ ≤ z ⁻¹ᵁ O) (hzv : ∀ b, ⊤ ≤ zv b ⁻¹ᵁ O)
    (hk : ⊤ ≤ (z ≫ toFlag M) ⁻¹ᵁ X.F.U k) (ho : ⊤ ≤ z ⁻¹ᵁ M.off)
    (hi : ⊤ ≤ z ⁻¹ᵁ (LB.div M.K.bundle ((L₀ X Z (FlagTan.kap Dw)).pull M.σ)).U (i, flagIdx M _ k)),
    X.F.ChartFr k (z ≫ toFlag M) hk Q → FrBor t Q P → IsTanFrame (psiSet H) P v →
    (∀ b, zv b ≫ toFlag M = X.ptY (v b)) →
    H0.val (B := LB.div M.K.bundle ((L₀ X Z (FlagTan.kap Dw)).pull M.σ)) z (i, flagIdx M _ k) ho hi ω *
        (Matrix.of fun a b => (evalPt (zv (tanOrd Dw b)) O (hzv _) (g a)).snd).det =
      (∏ ix, t ix ^ exOf Dw (FlagTan.kap Dw) 0 ix).val * evalPt z O hz (M.K.jacobian i hO g)
structure CanId where

  ω : H0 M.str (LB.div M.K.bundle ((L₀ X Z (FlagTan.kap Dw)).pull M.σ)) M.off

  unit : NowhereZero ω

  isKS : IsKS M ω
variable {r : ℕ} (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (P : WtPar Dw)
variable (Z) in

instance (priority := high) cuspAddCommGroup (la : AllWt.Weight Dw) : AddCommGroup (Cusp Z U la) :=
  Submodule.addCommGroup _
variable (Z) in

instance (priority := high) cuspModule (la : AllWt.Weight Dw) : Module c.F (Cusp Z U la) := Submodule.module _
variable (X Z) in

abbrev Choice : Type 1 :=
  Resol (common₀ X Z) (U₀ X Z) (dimFlag Dw) (space X Z U P.u₁) (space X Z U P.u₂)
variable {U P} (R : Choice X Z U P) (ω : CanId R.toModif)
def adjSec (h₁ : FreeOnOpen X Z U P.u₁) (j : ℕ) : Cusp Z U (P.wt j) →ₗ[c.F] H0 R.str (R.adj j) R.off :=
  (R.adjEquiv ω.ω ω.unit h₁ j (P.kap_add j)).toLinearMap ∘ₗ R.pullOff ∘ₗ cuspSec X Z U (P.wt j)
theorem adjSec_injective (h₁ : FreeOnOpen X Z U P.u₁) (j : ℕ) : Function.Injective (adjSec R ω h₁ j) :=
  (R.adjEquiv ω.ω ω.unit h₁ j (P.kap_add j)).injective.comp
    ((R.bijective_pullOff (isLB_L₀ X Z _)).1.comp (cuspSec_injective X Z U _))
def adjGlobal (j : ℕ) : Submodule c.F (H0 R.str (R.adj j) R.off) := LinearMap.range (restr le_top)
variable (x : ℝ) {D : Formalism.BasicNotions.D7} (V : (c.F →+* ℂ) → Formalism.BasicNotions.TH.HSp D)
  (dict : ∀ σ, Formalism.L2.Theta.GA D (V σ) → Σ k, FD.Frame ((U σ).X k).Ψ r)
variable (Z U) in

abbrev CuspFrame (la : AllWt.Weight Dw) : Type :=
  LatFrame (normOn U x V dict Z (wtOf Dw la 0)) (latOn U Z (wtOf Dw la 0))
variable {x V dict} in

theorem nonempty_cuspFrame {la : AllWt.Weight Dw} (h : GoodOn U x V dict Z (wtOf Dw la 0)) :
    Nonempty (CuspFrame Z U x V dict la) :=
  let ⟨N, n, b, w, A, hf⟩ := CompHt.exists_isFrame CompHt.conj_comp_ne
    (fun σ f => CompHt.petOn_conj U x V dict Z _ σ f.1) h.1 h.2.1 h.2.2
  ⟨⟨N, n, b, w, A, hf⟩⟩
structure Ready : Prop where

  conn : GeometricallyConnected R.str

  one_le : 1 ≤ dimFlag Dw

  le_T : dimFlag Dw + 1 ≤ P.T

  ext₁ : Extends X Z U P.u₁

  ext₂ : Extends X Z U P.u₂

  free₁ : FreeOnOpen X Z U P.u₁

  free₂ : FreeOnOpen X Z U P.u₂

  good : ∀ j ≤ P.T, GoodOn U x V dict Z (wtOf Dw (P.wt j) 0)

  global_le : ∀ j ≤ P.T, adjGlobal R j ≤ LinearMap.range (adjSec R ω free₁ j)

  le_global : LinearMap.range (adjSec R ω free₁ 0) ≤ adjGlobal R 0
variable {R ω x V dict} (h : Ready R ω x V dict) (f₁ : CuspFrame Z U x V dict P.u₁) (f₂ : CuspFrame Z U x V dict P.u₂)
  (th : R.L.Sec) (k : Consts)
def Ready.geo : Geo c.F :=
  R.geo (dense_U₀ X Z) h.conn h.one_le h.free₁ h.free₂ h.ext₁.equiv h.ext₂.equiv f₁ f₂ th k.abelian₂
def Ready.data : Data c.F :=
  dataOf (S := fun j => Cusp Z U (P.wt j)) (Nm := fun j => normOn U x V dict Z (wtOf Dw (P.wt j) 0))
    (M := fun j => latOn U Z (wtOf Dw (P.wt j) 0)) (h.geo f₁ f₂ th k) P.T h.le_T (adjSec R ω h.free₁) (adjSec_injective R ω h.free₁)
    (fun j hj => nonempty_cuspFrame (h.good j hj)) h.global_le h.le_global k
namespace Ready
example : (h.data f₁ f₂ th k).U = R.off ∧ (h.data f₁ f₂ th k).L = LB.div ((L₀ X Z P.u₁).pull R.σ) R.Δ₁.P ∧
    (h.data f₁ f₂ th k).L₂ = LB.div ((L₀ X Z P.u₂).pull R.σ) R.Δ₂.P ∧
    (h.data f₁ f₂ th k).LA = (L₀ X Z (P.u₂ + dimFlag Dw • P.u₁)).pull R.σ ∧ (h.data f₁ f₂ th k).e = R.e :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩
def equivV {j : ℕ} (hj : j ≤ P.T) : Cusp Z U (P.wt j) ≃ₗ[c.F] (h.data f₁ f₂ th k).V j :=
  dataEquiv (S := fun j => Cusp Z U (P.wt j)) (Nm := fun j => normOn U x V dict Z (wtOf Dw (P.wt j) 0))
    (M := fun j => latOn U Z (wtOf Dw (P.wt j) 0)) (h.geo f₁ f₂ th k) P.T h.le_T (adjSec R ω h.free₁) (adjSec_injective R ω h.free₁)
    (fun j hj => nonempty_cuspFrame (h.good j hj)) h.global_le h.le_global k hj
end Ready
end Data
def be (N : OT.Num) : ℝ := Real.exp N.lbe
def Consts.ofTable (N : OT.Num) (h : 0 ≤ N.lbe) (lam lamD lamT J : ℝ) (hD : 0 ≤ lamD) (hT : 0 ≤ lamT) : Consts :=
  ⟨Real.exp lam, be N, Real.exp lamD, Real.exp lamT, J, Real.one_le_exp h, Real.one_le_exp hD, Real.one_le_exp hT⟩
example (N : OT.Num) (h : 0 ≤ N.lbe) : (Consts.ofTable N h 0 0 0 0 le_rfl le_rfl).beta = be N ∧ 1 ≤ be N :=
  ⟨rfl, Real.one_le_exp h⟩
end GlobalTheory.CompHS


