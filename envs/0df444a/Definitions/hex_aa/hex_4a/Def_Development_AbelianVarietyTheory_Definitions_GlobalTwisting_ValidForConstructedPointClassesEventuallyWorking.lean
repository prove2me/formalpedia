-- Prove2me | Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
-- name    : Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T14:14:04.706161+00:00
-- url     : https://prove2.me/theorems/aa4acc16-dc32-5704-8175-7727862a05fc
-- title:
--   Valid For Constructed Point Classes Eventually Working
-- statement:
--   Definitions and structural lemmas for Valid For Constructed Point Classes Eventually Working, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ValidForConstructedPointClassesEventuallyWorking.lean

import Mathlib
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RationalRootsDef
import Definitions.hex_30.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FamilyClassSevenDutiesAndStableLattices
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_87.hex_10.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_Scales
import Theorems.hex_9d.hex_c8.Thm_Formalism_BasicNotions_D7_NodeGap_mono
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_b1.hex_60.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_ShortG_mono
import Theorems.hex_cd.hex_fc.Thm_Formalism_MainNotions_Pk_EvD_mono
import Theorems.hex_f0.hex_a4.Thm_Formalism_MainNotions_Pk_EvD_of_all
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_76.hex_3b.Thm_GlobalTheory_EX_DQ_familyClass_points_satisfy_objectProperty
import Theorems.hex_05.hex_f0.Thm_GlobalTheory_EX_HostVal_mono
import Theorems.hex_0a.hex_27.Thm_GlobalTheory_FamGerm_Pt1_Red_mono
import Theorems.hex_00.hex_ed.Thm_GlobalTheory_Mem_Base_RootsIn_mono
import Theorems.hex_76.hex_ff.Thm_GlobalTheory_Mem_Top_GatNum_ofPt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Fc
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top
def EvGd (p : Ctx → Prop) : Prop :=
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ eps C8 C5 c6 Cb : ℝ, 0 < eps → eps ≤ ε0 → eps < 1 / 52 → 1 ≤ C8 → ∃ K0 : TransportedAlt,
    ∀ C : FC, Std C → C.P.Cpde = C8 → C.Large K0 C.P.CF → ∃ c1 : ℝ, ∀ cD ≥ c1, ∃ c2 : ℝ, ∀ ch ≥ c2, ∃ x0 : ℝ,
      ∀ K : Ctx, K.C = C → K.cD = cD → K.ch = ch → K.s.eps = eps → x0 ≤ K.s.x →
        ChGood K.s K.C C5 c6 Cb K.cD K.ch K.P K.a K.b K.c → p K
structure BPt (K : Ctx) : Type 1 where
  X : Stages
  f : Fr X.B.toPre
  T : TwDat X.B
  c : V4.Core K X f T
  Y : Lay X.toD7
  hY : layObj Y = c.O
  p : LedPart K.C Y
  sc : p.L.sc = K.s
  wt : WtEq p.L K.a K.b
  val : Val K.C K.cD K.ch p.L
  canon : CanonInst p.ta.Gx
  good : ∃ C5 c6 Cb : ℝ, ChGood K.s K.C C5 c6 Cb K.cD K.ch K.P K.a K.b K.c
  recOK : RecOK K.s K.C K.cD X.toD7
  ledOK : LedOK K.s K.C K.cD K.ch Y K.a K.b
  used : DQ.TupUsedAt X.toD7
  twAll : DQ.TwAllAt X.toD7 Y.nch Y.xd
abbrev BPt.D {K : Ctx} (β : BPt K) : D7 := β.p.pt.D
abbrev BPt.O {K : Ctx} (β : BPt K) : Obj β.D := Obj.ofPt β.p.pt
abbrev BPt.Is {K : Ctx} (β : BPt K) (Q : V4.Slot) : Prop := Q K β.X β.f β.T β.c
def RecAtK (QL : Ctx → ∀ D : D7, Lay D → Prop) : Prop :=
  Ev fun K => ∃ (D : D7) (Y : Lay D), Over D K.P K.Lv ∧ RecOK K.s K.C K.cD D ∧ LedOK K.s K.C K.cD K.ch Y K.a K.b ∧
    LocalQuadraticParts.TWAt D Y.nch Y.xd ∧ QL K D Y
def FromCoreK (Q : V4.Slot) (K : Ctx) (D : D7) (Y : Lay D) : Prop :=
  ∃ (X : Stages) (f : Fr X.B.toPre) (T : TwDat X.B) (c : V4.Core K X f T), Q K X f T c ∧
    (⟨D, layObj Y⟩ : Σ D : D7, Obj2 D) = ⟨X.toD7, c.O⟩
abbrev objAt {eps : ℝ} (Fm : FamP eps) (x : ℝ) (hx : Fm.x1 < x) (i : Fm.Ix x) : Obj (Fm.D x i) :=
  ⟨Fm.L x i, Fm.gatT x i, Fm.Gx x i, Fm.Gy x i, Fm.GK, Fm.X x i, Fm.cX, Fm.ex x hx i⟩
abbrev BdT : Type 2 := ∀ D : D7, Obj D → ℝ → Type 1
abbrev BdP (Bd : BdT) : Type 1 := ∀ (D : D7) (O : Obj D) (c : ℝ), Bd D O c → Prop
abbrev LkT (Bd : BdT) : Type 1 := ∀ (K : Ctx) (β : BPt K) (c : ℝ), Bd β.D β.O c → Prop
abbrev RawSel (Bd : BdT) (𝒜 : FamClass) : Type 1 :=
  ∀ {eps : ℝ} (Fm : FamP eps) (_ : 𝒜 Fm) (x : ℝ) (hx : Fm.x1 < x) (i : Fm.Ix x), Bd (Fm.D x i) (objAt Fm x hx i) Fm.Csz
structure Par where
  eps : ℝ
  C : FC
  cD : ℝ
  ch : ℝ
  C5 : ℝ
  c6 : ℝ
  Cb : ℝ
def Par.Pos (κ : Par) : Prop := 0 < κ.C5 ∧ 0 < κ.c6 ∧ 0 < κ.Cb
def ParEv (q : Par → Prop) : Prop :=
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ eps C8 C5 c6 Cb : ℝ, 0 < eps → eps ≤ ε0 → eps < 1 / 52 → 1 ≤ C8 → ∃ K0 : TransportedAlt,
    ∀ C : FC, Std C → C.P.Cpde = C8 → C.Large K0 C.P.CF → ∃ c1 : ℝ, ∀ cD ≥ c1, ∃ c2 : ℝ, ∀ ch ≥ c2,
      q ⟨eps, C, cD, ch, C5, c6, Cb⟩
def Par.Of (κ : Par) (K : Ctx) : Prop :=
  K.C = κ.C ∧ K.cD = κ.cD ∧ K.ch = κ.ch ∧ K.s.eps = κ.eps ∧ ChGood K.s K.C κ.C5 κ.c6 κ.Cb K.cD K.ch K.P K.a K.b K.c
def EvP (p : Par → Ctx → Prop) : Prop :=
  ParEv fun κ => κ.Pos → ∃ x0 : ℝ, ∀ K : Ctx, κ.Of K → x0 ≤ K.s.x → p κ K
theorem ParEv.mono {p q : Par → Prop} (h : ∀ κ, p κ → q κ) (hp : ParEv p) : ParEv q := by
  obtain ⟨a, ha, hp⟩ := hp
  refine ⟨a, ha, fun e C8 C5 c6 Cb he hle h52 h8 => ?_⟩
  obtain ⟨K, hK⟩ := hp e C8 C5 c6 Cb he hle h52 h8
  refine ⟨K, fun C hC hC8 hL => ?_⟩
  obtain ⟨a1, ha1⟩ := hK C hC hC8 hL
  refine ⟨a1, fun cD hcD => ?_⟩
  obtain ⟨a2, ha2⟩ := ha1 cD hcD
  exact ⟨a2, fun ch hch => h _ (ha2 ch hch)⟩
theorem ParEv.of_all {p : Par → Prop} (h : ∀ κ, p κ) : ParEv p :=
  ⟨1, one_pos, fun _ _ _ _ _ _ _ _ _ => ⟨⟨0, fun _ => 0, fun _ => 0, fun _ => 0⟩, fun _ _ _ _ => ⟨0, fun _ _ => ⟨0, fun _ _ => h _⟩⟩⟩⟩
theorem ParEv.choose {α : Type} [Nonempty α] {r : Par → α → Prop} (h : ParEv fun κ => ∃ a, r κ a) :
    ∃ f : Par → α, ParEv fun κ => r κ (f κ) :=
  ⟨fun κ => Classical.epsilon (r κ), h.mono fun _ H => Classical.epsilon_spec H⟩
theorem EvP.of_all {p : Par → Ctx → Prop} (h : ∀ κ K, κ.Of K → p κ K) : EvP p :=
  ParEv.of_all fun κ _ => ⟨0, fun K hk _ => h κ K hk⟩
def RecExP (QO : Par → ∀ D : D7, Obj D → Prop) : Prop :=
  ParEv fun κ => ∃ cs x0 : ℝ, 0 < cs ∧
    ∀ (s : Scale) (P : PreCh) (a b : P.R.A → ℤ) (c : P.Word → Fin (P.R.k - 2) → Bool),
      s.eps = κ.eps → x0 ≤ s.x → ChGood s κ.C κ.C5 κ.c6 κ.Cb κ.cD κ.ch P a b c →
      ∃ (du : P.Word → ℕ) (Ds : ℝ), (∀ u, 0 < du u) ∧ 0 < Ds ∧
        (∀ u, cs * P.R.m * s.L ≤ Real.log ((Ds / du u) ^ ((1 : ℝ) / (P.R.f * P.R.k)) *
          GamS κ.C s P.R ^ (-(2 : ℝ) / (P.R.f * P.R.k)))) ∧
        ∀ Lv : LevCh P, Lv.duStar = du → Lv.Dstar = Ds → Lv.GamP = GamS κ.C s P.R →
          ∃ (D : D7) (Y : Lay D), Over D P Lv ∧ RecOK s κ.C κ.cD D ∧ LedOK s κ.C κ.cD κ.ch Y a b ∧ LocalQuadraticParts.TWAt D Y.nch Y.xd ∧
            ∀ p : LedPart κ.C Y, p.L.sc = s → WtEq p.L a b → Val κ.C κ.cD κ.ch p.L → CanonInst p.ta.Gx →
              QO κ p.pt.D (Obj.ofPt p.pt)
def ObjCP (Q : Par → PtProp) : Prop :=
  ParEv fun κ => ∃ x0 : ℝ,
    ∀ (s : Scale) (R : Ranks) (H : Host R) (q0 : ℕ) (a b : R.A → ℤ) (M : ℕ)
      (c : Fin M → Fin (R.k - 2) → Bool) (u0 : ℕ), s.eps = κ.eps → x0 ≤ s.x → RankVal s R → H.CT2 = κ.C.CT2 →
      HostGood s κ.C.P.Cpde κ.C5 κ.c6 κ.Cb H q0 → q0 = DC.q0H H → WinOK s κ.C.GK H a b →
      M = ⌈3 * Real.exp (κ.C.CGam * (R.m : ℝ) ^ 5 * R.f * s.L) ^ 2 * s.x ^ κ.C.P.CF⌉₊ → Function.Injective c → u0 < R.n →
      ∃ p : Pt κ.C, p.L.sc = s ∧ Val κ.C κ.cD κ.ch p.L ∧ HostArith p.D.host ∧ p.From H a b c u0 ∧ CanonInst p.ta.Gx ∧ p.Has (Q κ)
def KitCPW (la : ℝ) (Q : Par → PtProp) : Prop :=
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ eps : ℝ, 0 < eps → eps ≤ ε0 → eps < 1 / 52 → ∃ (CT2 C8 C5 c6 Cb : ℝ) (K0 : TransportedAlt),
    1 ≤ C8 ∧ 0 < C5 ∧ 0 < c6 ∧ 0 < Cb ∧
    ∀ C : FC, Std C → C.CT2 = CT2 → C.P.Cpde = C8 → C.Large K0 C.P.CF → ∃ c1 : ℝ, ∀ cD ≥ c1, ∃ c2 : ℝ, ∀ ch ≥ c2,
      ∃ x0 : ℝ, ∃ S : Scales la, ∀ s : Scale, s.eps = eps → x0 ≤ s.x → S.Mem s →
        ∃ k : Kit C cD ch s, ∀ i, (k.pt i).Has (Q ⟨eps, C, cD, ch, C5, c6, Cb⟩) ∧ ThickSetLowerBound (k.pt i).L ∧ ChBad_at (k.pt i).ta.Gx Cb ∧
          ChQD_at (k.pt i).D (k.pt i).L.sc.x (k.pt i).L.sc.eps C5
def KitCP (Q : Par → PtProp) : Prop := ∃ la : ℝ, 1 < la ∧ KitCPW la Q
structure Link (κ : Par) {eps : ℝ} (Fm : FamP eps) : Prop where
  eps_eq : κ.eps = eps
  pos : κ.Pos
  std : Std κ.C
  pre : Fm.cPre = κ.C.cPre
  out : (DC.setTu Fm κ.C.CTu).cOut = κ.C.cOut
  mid : Fm.cMid = κ.C.cMid
  last : Fm.cLast = κ.C.cLast
def clsP (QO : Par → ∀ D : D7, Obj D → Prop) : FamClass := fun Fm => ∃ κ : Par, Link κ Fm ∧ DQ.cls7 (QO κ) Fm
variable {Bd : BdT} (Q : V4.Slot) (Lk : LkT Bd)
def Built (κ : Par) : BdP Bd := fun D O c b =>
  ∃ (K : Ctx) (β : BPt K) (b' : Bd β.D β.O c), κ.Of K ∧ β.Is Q ∧ Lk K β c b' ∧
    (⟨D, O, b⟩ : Σ (D : D7) (O : Obj D), Bd D O c) = ⟨β.D, β.O, b'⟩
def QOf (E : Par → BdP Bd) (κ : Par) : ∀ D : D7, Obj D → Prop := fun D O =>
  κ.Pos → ∀ c : ℝ, ∃ b : Bd D O c, Built Q Lk κ D O c b ∧ E κ D O c b
def cls (E : Par → BdP Bd) : FamClass := clsP (QOf Q Lk E)
def ExB : Prop := EvP fun _ K => ∀ β : BPt K, β.Is Q → ∀ c : ℝ, ∃ b : Bd β.D β.O c, Lk K β c b
def RowE (E : Par → BdP Bd) : Prop :=
  EvP fun κ K => ∀ β : BPt K, β.Is Q → ∀ (c : ℝ) (b : Bd β.D β.O c), Lk K β c b → E κ β.D β.O c b
def IsSel (E : Par → BdP Bd) (𝒜 : FamClass) (σ : RawSel Bd 𝒜) : Prop :=
  ∀ {eps : ℝ} (Fm : FamP eps) (hc : 𝒜 Fm), ∃ κ : Par, Link κ Fm ∧ DQ.cls7 (fun _ _ => True) Fm ∧
    ∀ (x : ℝ) (hx : Fm.x1 < x) (i : Fm.Ix x), Built Q Lk κ _ _ _ (σ Fm hc x hx i) ∧ E κ _ _ _ (σ Fm hc x hx i)
def Row (H : ∀ 𝒜 : FamClass, RawSel Bd 𝒜 → Prop) : Prop :=
  ∃ E : Par → BdP Bd, RowE Q Lk E ∧ ∀ (𝒜 : FamClass) (σ : RawSel Bd 𝒜), IsSel Q Lk E 𝒜 σ → H 𝒜 σ
def AtAll (R : BdP Bd) : ∀ 𝒜 : FamClass, RawSel Bd 𝒜 → Prop := fun 𝒜 σ =>
  ∀ {eps : ℝ} (Fm : FamP eps) (hc : 𝒜 Fm) (x : ℝ) (hx : Fm.x1 < x) (i : Fm.Ix x), R _ _ _ (σ Fm hc x hx i)
theorem cls_at {E : Par → BdP Bd} {eps : ℝ} (Fm : FamP eps) (hc : cls Q Lk E Fm) (x : ℝ) (hx : Fm.x1 < x) (i : Fm.Ix x) :
    ∃ b : Bd (Fm.D x i) (objAt Fm x hx i) Fm.Csz, Built Q Lk (Classical.choose hc) _ _ _ b ∧ E (Classical.choose hc) _ _ _ b :=
  DQ.familyClass_points_satisfy_objectProperty _ Fm (Classical.choose_spec hc).2 x hx i (Classical.choose_spec hc).1.pos Fm.Csz
def pick (E : Par → BdP Bd) : RawSel Bd (cls Q Lk E) := fun Fm hc x hx i => Classical.choose (cls_at Q Lk Fm hc x hx i)
variable {Q Lk}
theorem RowE.of_all {E : Par → BdP Bd}
    (h : ∀ (κ : Par) (K : Ctx) (β : BPt K) (c : ℝ) (b : Bd β.D β.O c), κ.Of K → β.Is Q → Lk K β c b → E κ _ _ c b) :
    RowE Q Lk E := EvP.of_all fun κ K hk β hq c b hl => h κ K β c b hk hq hl
theorem Row.of_sel {H : ∀ 𝒜 : FamClass, RawSel Bd 𝒜 → Prop}
    (h : ∀ (𝒜 : FamClass) (σ : RawSel Bd 𝒜), IsSel Q Lk (fun _ _ _ _ _ => True) 𝒜 σ → H 𝒜 σ) : Row Q Lk H :=
  ⟨_, RowE.of_all fun _ _ _ _ _ _ _ _ => trivial, h⟩
section Map
variable {Bd' : BdT} {Q' : V4.Slot} {Lk' : LkT Bd'} (π : ∀ D O c, Bd D O c → Bd' D O c)
def RawSel.map {𝒜 : FamClass} (σ : RawSel Bd 𝒜) : RawSel Bd' 𝒜 := fun Fm hc x hx i => π _ _ _ (σ Fm hc x hx i)
end Map
abbrev Bd0 : BdT := fun _ _ _ => PUnit
def Row0 (Q : V4.Slot) (H : FamClass → Prop) : Prop := Row (Bd := Bd0) Q (fun _ _ _ _ => True) fun 𝒜 _ => H 𝒜
theorem Row0.of_all {H : FamClass → Prop} (h : ∀ 𝒜 : FamClass, H 𝒜) : Row0 Q H := Row.of_sel fun 𝒜 _ _ => h 𝒜
abbrev W1 (𝒜 : FamClass) : FamClass := fun Fm =>
  ((𝒜 Fm ∧ DC.DGamDvdF Fm ∧ DC.TameDistinctF Fm ∧ BoxesF Fm ∧ QDRowsF Fm ∧ Fm.CYL ≤ 9) ∧ Formalism.MainNotions.Pk.DGamSmooth Fm) ∧ TwGood Fm
abbrev W3 (𝒜 : FamClass) : FamClass := fun Fm =>
  W1 𝒜 Fm ∧ (∃ CH : ℝ, ChosenE Fm 3 CH) ∧ TuSize Fm ∧ DGamSize Fm
def EvC (R : ∀ D : D7, Obj D → Prop) (𝒜 : FamClass) : Prop :=
  Closed (W3 𝒜) fun Fm _ => ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ (hx : Fm.x1 < x) (i : Fm.Ix x), R (Fm.D x i) (objAt Fm x hx i)
def EvCC {α : Type} (R : α → ∀ D : D7, Obj D → Prop) (𝒜 : FamClass) : Prop :=
  Closed (W3 𝒜) fun Fm _ => ∃ (a : α) (x0 : ℝ), ∀ x, x0 ≤ x → ∀ (hx : Fm.x1 < x) (i : Fm.Ix x), R a (Fm.D x i) (objAt Fm x hx i)
example : ExB (Bd := Bd0) Q fun _ _ _ _ => True := EvP.of_all fun _ _ _ _ _ _ => ⟨PUnit.unit, trivial⟩
end GlobalTheory.Fc
end


