-- Prove2me | Definitions.hex_c3.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_MemberChainFormsLevelPrimeEqMember
-- name    : Development_AbelianVarietyTheory_Definitions_GaloisGeometry_MemberChainFormsLevelPrimeEqMember
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:27:52.488872+00:00
-- url     : https://prove2.me/theorems/c3ba9475-47f4-5a7a-b0cb-43d2aa02baec
-- title:
--   Member Chain Forms Level Prime Eq Member
-- statement:
--   Definitions and structural lemmas for Member Chain Forms Level Prime Eq Member, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/MemberChainFormsLevelPrimeEqMember.lean

import Mathlib
import Definitions.hex_c8.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_BaseLevels_LevelsGEmpty
import Definitions.hex_25.hex_c1.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_MemAll
import Definitions.hex_75.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ClsChartedLabAt
import Definitions.hex_60.hex_c9.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_CompInjLocJ
import Definitions.hex_e0.hex_20.Def_Formalism_SharpRestriction_GrowthBounds_TwistedLevelAgreement_StepInTwK
import Definitions.hex_56.hex_fd.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_TiedCls
import Definitions.hex_e8.hex_4e.Def_Formalism_LocalToGlobal_HermitianForms_BothLemmas
import Definitions.hex_74.hex_5b.Def_Formalism_LocalToGlobal_HermitianForms_BothSym
import Definitions.hex_a8.hex_44.Def_Formalism_LocalToGlobal_HermitianForms_ExtraSym
import Definitions.hex_e7.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_LocTiesOf
import Definitions.hex_e0.hex_40.Def_Formalism_LocalToGlobal_InertKernelTheory_ProjRSurj
import Definitions.hex_31.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsMidLevIff
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_ba.hex_f1.Thm_Formalism_BasicNotions_DGamMink_chTw
import Theorems.hex_38.hex_03.Thm_Formalism_ELL_VeluCoordinateMaps_mem
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_fd.hex_fd.Thm_Formalism_L2_Col_CharT_WeilTied_ok
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_01.hex_4e.Thm_Formalism_L2_Col_siteGood_prime_torsion
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_0b.hex_59.Thm_Formalism_L2_G_finite_compG
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_af.hex_79.Thm_Formalism_L2_Ker_U_eq
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_b1.hex_24.Thm_Formalism_MainNotions_G_ChartsLv_levelsG_cover
import Theorems.hex_a9.hex_6a.Thm_Formalism_MainNotions_G_KAat_IsCG_chart
import Theorems.hex_0c.hex_5b.Thm_Formalism_MainNotions_G_KAat_IsCG_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_be.hex_76.Thm_Formalism_MainNotions_OrbitPlaces_KG_loc
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
section
namespace GlobalTheory.Port
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ChartsLv
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Formalism.MainNotions.G.CmpJ
  Formalism.MainNotions.G.CmpJ.AgreeLv Formalism.MainNotions.G.KAat
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X0 : Formalism.L2.Herm.Herm0 D) (u : D.what₂.Word) (w : D.what₂.places.Pl)
  (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
def frB {N : ℕ} (B : GL (Fin N) D.host.E) (w' : HeightOneSpectrum (𝓞 D.host.F))
    (h : ((D.what₂.places.resChar w : ℕ) : 𝓞 D.host.F) ∈ w'.asIdeal) : GL (Fin N) (w'.adicCompletion D.host.F) :=
  bc (((RingHom.fst _ _).comp ((X0.g u w hg).spl w' h).toRingHom).comp
    (inclE (F := D.host.F) (w'.adicCompletion D.host.F))) B
def IsBaseAt {N : ℕ} (B : GL (Fin N) D.host.E) (Lb : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) : Prop :=
  ∀ (w' : HeightOneSpectrum (𝓞 D.host.F)) (h : ((D.what₂.places.resChar w : ℕ) : 𝓞 D.host.F) ∈ w'.asIdeal)
    (t : Fin N → w'.adicCompletion D.host.F),
    (∃ x ∈ Formalism.L2.Herm.locL w' Lb, ∀ a, ((X0.g u w hg).spl w' h (x a)).1 = t a) ↔
      ∀ a, (((frB X0 u w hg B w' h)⁻¹ : GL (Fin N) (w'.adicCompletion D.host.F)) :
        Matrix (Fin N) (Fin N) (w'.adicCompletion D.host.F)).mulVec t a ∈ w'.adicCompletionIntegers D.host.F
variable {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P}
section Step
variable {u} {i : ℕ} {hi : i + 1 ≤ D.R.m}
def ulocOf (Fo : FormsIn M (i + 1) hi) (β : Fo.Ch) (v : HeightOneSpectrum (𝓞 D.host.F)) :
    Subgroup (GL (Fin (D.sp.X (i + 1)).rank) (D.host.E ⊗[D.host.F] v.adicCompletion D.host.F)) :=
  ((Fo.K β).lev.Uloc v).comap (reGL (rankN D (i + 1) hi) _).toMonoidHom
def lbOf (Fo : FormsIn M (i + 1) hi) (β : Fo.Ch) : Submodule (𝓞 D.host.E) (Fin (D.sp.X (i + 1)).rank → D.host.E) :=
  reL (rankN D (i + 1) hi).symm (Fo.K β).lev.Lb
set_option maxHeartbeats 4000000 in

theorem sameU_of (Fo : FormsIn M (i + 1) hi) (β : Fo.Ch) : SameUlocJ hi (Fo.K β).lev (ulocOf Fo β) := by
  intro v
  exact (Subgroup.map_comap_eq_self_of_surjective (reGL (rankN D (i + 1) hi) _).surjective _).symm
end Step
set_option maxHeartbeats 1000000 in

structure StepD {i : ℕ} {hi : i + 1 ≤ D.R.m} (Fo : FormsIn M (i + 1) hi) where

  B : GL (Fin (D.sp.X (i + 1)).rank) D.host.E
  B_lat : ∀ β, IsBaseAt X0 u w hg B (lbOf Fo β)

  ψ : ∀ β, awayG D.sp.cm.sig (D.sp.X (i + 1)).gram (ulocOf Fo β) (D.what₂.places.resChar w) →* (D.gat u w hg).Oˣ

  fin : ∀ β, Finite (compG D.sp.cm.sig (D.sp.X (i + 1)).gram (ulocOf Fo β) (D.what₂.places.resChar w))
variable {X0 u w hg}
def StepD.chart {i : ℕ} {hi : i + 1 ≤ D.R.m} {Fo : FormsIn M (i + 1) hi} (S : StepD X0 u w hg Fo) (β : Fo.Ch) :
    ChartG (X0.g u w hg) (D.sp.X (i + 1)).rank where
  J := (D.sp.X (i + 1)).gram
  Lb := lbOf Fo β
  Uloc := ulocOf Fo β
  fr := frB X0 u w hg S.B
  fr_lat := S.B_lat β
  ψ := S.ψ β
  eps := 1
  fin := S.fin β
variable (X0 u w hg) (M)
structure SiteD where
  Fo : ∀ i (hi : i + 1 ≤ D.R.m), FormsIn M (i + 1) hi
  chFin : ∀ i hi, Finite (Fo i hi).Ch
  S : ∀ i hi, StepD X0 u w hg (Fo i hi)
variable {X0 u w hg M}
theorem rank_of (X0 : Formalism.L2.Herm.Herm0 D) (Fl : Fills (D.gat u w hg)) (ht : Fl.t = D.R.t) (i : ℕ) (hi : i < D.R.m) :
    (D.gat u w hg).P.m + (i + 1) * (Fl.t + 1) + 1 = (D.sp.X (i + 1)).rank := by
  have hk : (D.gat u w hg).P.m + 1 = D.R.k := (X0.g u w hg).rk
  have hr : (D.sp.X (i + 1)).rank = D.R.N (i + 1) := rankN D (i + 1) (by omega)
  rw [hr]
  show _ = D.R.k + (i + 1) * (D.R.t + 1)
  rw [ht, ← hk]
  ring
namespace SiteD
variable (Z : SiteD X0 u w hg M) (Fl : Fills (D.gat u w hg)) (ht : Fl.t = D.R.t)
def lv : Levels Fl :=
  haveI := Z.chFin
  levelsG (X0.g u w hg) Fl D.R.m (fun i => (D.sp.X (i + 1)).rank) (fun i hi => rank_of X0 Fl ht i hi)
    (fun i hi => (Z.Fo i hi).Ch) (fun i hi β => (Z.S i hi).chart β)
set_option maxHeartbeats 4000000 in

def loc (i : ℕ) (hi : i + 1 ≤ D.R.m) : LocIn X0 u w hg (Z.lv Fl ht) i (Z.Fo i hi).Ch :=
  haveI := Z.chFin
  haveI : ∀ β, Fintype ((Z.S i hi).chart β).comp := fun β => @Fintype.ofFinite _ ((Z.S i hi).fin β)
  locInOf (fun β => ((Z.S i hi).chart β).comp) (fun β a => ⟨hi, β, a⟩)
    (levelsG_cover (X0.g u w hg) Fl D.R.m (fun i => (D.sp.X (i + 1)).rank) (fun i hi => rank_of X0 Fl ht i hi)
      (fun i hi => (Z.Fo i hi).Ch) (fun i hi β => (Z.S i hi).chart β) i hi)
    (fun β => lbOf (Z.Fo i hi) β) (fun β => ulocOf (Z.Fo i hi) β) (Z.S i hi).ψ
    (fun β => levelsG_tie (X0.g u w hg) Fl D.R.m (fun i => (D.sp.X (i + 1)).rank) (fun i hi => rank_of X0 Fl ht i hi)
      (fun i hi => (Z.Fo i hi).Ch) (fun i hi β => (Z.S i hi).chart β) i hi β)
    (Z.S i hi).B
theorem loc_Uloc (i : ℕ) (hi : i + 1 ≤ D.R.m) : (Z.loc Fl ht i hi).Uloc = fun β => ulocOf (Z.Fo i hi) β := rfl
theorem frRat (i : ℕ) (hi : i + 1 ≤ D.R.m) (β : (Z.Fo i hi).Ch) : FrRatJ ((Z.loc Fl ht i hi).t β) (Z.loc Fl ht i hi).B := by
  intro w' h
  rfl
theorem sameU (i : ℕ) (hi : i + 1 ≤ D.R.m) (β : (Z.Fo i hi).Ch) :
    SameUlocJ hi ((Z.Fo i hi).K β).lev ((Z.loc Fl ht i hi).Uloc β) := by
  rw [Z.loc_Uloc Fl ht i hi]
  exact sameU_of (Z.Fo i hi) β
def st (Gt : GatTies D) (i : ℕ) (hi : i + 1 ≤ D.R.m) : StepIn M (i + 1) hi (gatJ (Z.lv Fl ht) (i + 1)) :=
  stepInOf hi (Z.Fo i hi) (Z.loc Fl ht i hi) (Gt.gat_pos u w hg)
end SiteD
variable {Tw : TwForms D} {μ : D.what₂.Tup}
def SiteD.inMem (Z : SiteD X0 u w hg (D.fm u)) (Tw : TwForms D) (Fl : Fills (D.gat u w hg)) (ht : Fl.t = D.R.t) (Gt : GatTies D) :
    CmpJIn Tw u D.what₂.mu0 w hg (Z.lv Fl ht) :=
  ⟨fun j hj => StepAt.ofMem (Z.st Fl ht Gt j hj)⟩
end GlobalTheory.Port
end
section
namespace GlobalTheory.Port
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ChartsLv
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Formalism.MainNotions.G.CmpJ
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem finite_compG_re {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {a b : ℕ} (h : a = b)
    (σ : E →ₐ[F] E) (J : Matrix (Fin a) (Fin a) E) (J' : Matrix (Fin b) (Fin b) E)
    (hJ : ∀ x y, J' x y = J (Fin.cast h.symm x) (Fin.cast h.symm y))
    (Uloc' : ∀ v : HeightOneSpectrum (𝓞 F), Subgroup (GL (Fin b) (E ⊗[F] v.adicCompletion F))) (p : ℕ)
    (hf : Finite (compG σ J' Uloc' p)) :
    Finite (compG σ J (fun v => (Uloc' v).comap (reGL h _).toMonoidHom) p) := by
  cases h
  have hJJ : J' = J := by
    ext x y
    rw [hJ]
    rfl
  subst hJJ
  have hU : (fun v => (Uloc' v).comap (reGL rfl _).toMonoidHom) = Uloc' := by
    funext v
    ext g
    exact Iff.rfl
  rw [hU]
  exact hf
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {i : ℕ} {hi : i + 1 ≤ D.R.m}
set_option maxHeartbeats 4000000 in

theorem fin_of (Fo : FormsIn M (i + 1) hi) (β : Fo.Ch) (p : ℕ) :
    Finite (compG D.sp.cm.sig (D.sp.X (i + 1)).gram (ulocOf Fo β) p) := by
  have hcls := Finite.of_surjective _ (Fo.K β).y_bij.2
  have hN : Finite (compG (sigD D) (gramN D (i + 1) hi) (Fo.K β).lev.Uloc p) :=
    finite_compG (σE := sigD D) (J := gramN D (i + 1) hi) (Uloc := (Fo.K β).lev.Uloc) (p := p)
      (U := (Fo.K β).lev.U) (hU := fun x hx => ((Fo.K β).lev.U_eq x).1 hx) (hfin := hcls)
  exact finite_compG_re (rankN D (i + 1) hi) (sigD D) (D.sp.X (i + 1)).gram (gramN D (i + 1) hi)
    (fun _ _ => rfl) (Fo.K β).lev.Uloc p hN
end GlobalTheory.Port
end
section
namespace GlobalTheory.Port
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ChartsLv
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Formalism.MainNotions.G.CmpJ
  Formalism.MainNotions.G.CmpJ.AgreeLv Formalism.MainNotions.G.KAat
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Mem
variable {D : D7} {u : D.what₂.Word} {eV : (D.mem u).A.vT ≃ PlT D u} {i : ℕ} {hi : i ≤ D.R.m} {K : ClsTied u i hi}
set_option maxHeartbeats 2000000 in

def formsInOne (V : ValTied u eV i hi K) (dt : DetTie K.lev) : FormsIn (D.fm u) i hi where
  T := (D.mem u).A.T
  bad := badG D
  eY := V.eY
  okW := fun _ => True
  Ch := Unit
  chOf := chU u i
  lat := clsCrd D u i hi
  K := oneChart K
  val := valTied_toG V
  tw := fun _ => DetTw.ofChiD dt (cTw D i)
end Mem
section Mem2
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
set_option maxHeartbeats 2000000 in

def formsInMid (F : FormsTiedSym D u Ch chOf) (i : ℕ) (h1 : 1 ≤ i) (h2 : i + 1 ≤ D.R.m) (dt : ∀ β, DetTie (F.ch i h1 h2 β).lev) :
    FormsIn (D.fm u) i (le_of_succ_m h2) where
  T := (D.mem u).A.T
  bad := badG D
  eY := F.eYC i h1 h2
  okW := fun _ => True
  Ch := Ch i
  chOf := chOf i
  lat := fun c => clsCrd D u i (le_of_succ_m h2) c
  K := F.ch i h1 h2
  val := F.valC i h1 h2
  tw := fun β => DetTw.ofChiD (dt β) (cTw D i)
structure MemDt (F : FormsTiedSym D u Ch chOf) where
  top : ∀ i (hi : i ≤ D.R.m) (h : i = D.R.m), DetTie (F.cls i hi (Or.inr h)).lev
  mid : ∀ i (h1 : 1 ≤ i) (h2 : i + 1 ≤ D.R.m) (β : Ch i), DetTie (F.ch i h1 h2 β).lev
open Classical in

def formsInMem (F : FormsTiedSym D u Ch chOf) (dt : MemDt F) (i : ℕ) (hi : i + 1 ≤ D.R.m) : FormsIn (D.fm u) (i + 1) hi :=
  if h : i + 1 = D.R.m then formsInOne (F.val (i + 1) hi (Or.inr h)) (dt.top (i + 1) hi h)
  else formsInMid F (i + 1) (one_le i) (by omega) (dt.mid (i + 1) (one_le i) (by omega))
end Mem2
section Rec
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : G.Inst D L} {Gl : G.LatInst D} {K : G.Consts} {Dx : DivX D} {cX : ExtraC}
  {ex : Extra D L hT Gi Gl K Dx cX}
theorem fl_t (ex : Extra D L hT Gi Gl K Dx cX) (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) : (Gl.Fl u w hg).t = D.R.t := by
  exact (ex.ker u w hg).fl_t
end Rec
end GlobalTheory.Port
end
section
namespace GlobalTheory.Port
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ChartsLv
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Formalism.MainNotions.G.CmpJ
  Formalism.MainNotions.G.CmpJ.AgreeLv Formalism.MainNotions.G.KAat
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Step
variable {D : D7} (X0 : Formalism.L2.Herm.Herm0 D) (u : D.what₂.Word) (w : D.what₂.places.Pl)
  (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
  {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {i : ℕ} {hi : i + 1 ≤ D.R.m}
def BaseEx (Fo : FormsIn M (i + 1) hi) : Prop :=
  ∃ B : GL (Fin (D.sp.X (i + 1)).rank) D.host.E,
    cT (sigD D : D.host.E →+* D.host.E) (reGL (rankN D (i + 1) hi) D.host.E B).1 * gramN D (i + 1) hi *
      (reGL (rankN D (i + 1) hi) D.host.E B).1 = 1 ∧ ∀ β, IsBaseAt X0 u w hg B (lbOf Fo β)
variable {u w hg}
set_option maxHeartbeats 1000000 in

def PsiEx (Fo : FormsIn M (i + 1) hi) (e : D.what₂.LL →+* (D.gat u w hg).Kf) : Prop :=
  ∀ β, ∃ ψ : awayG D.sp.cm.sig (D.sp.X (i + 1)).gram (ulocOf Fo β) (D.what₂.places.resChar w) →* (D.gat u w hg).Oˣ,
    UnitCharacterChartCompatibility hi (Fo.K β).lev e ψ
variable {X0}
def StepD.ofEx {Fo : FormsIn M (i + 1) hi} {e : D.what₂.LL →+* (D.gat u w hg).Kf} (hB : BaseEx X0 u w hg Fo) (hψ : PsiEx Fo e) :
    StepD X0 u w hg Fo where
  B := hB.choose
  B_lat := hB.choose_spec.2
  ψ := fun β => (hψ β).choose
  fin := fun β => fin_of Fo β _
end Step
section Rec
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : G.Inst D L} {Gl : G.LatInst D} {K : G.Consts} {Dx : DivX D} {cX : ExtraC}
  {ex : Extra D L hT Gi Gl K Dx cX}
end Rec
end GlobalTheory.Port
end
section
namespace GlobalTheory.Port
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ChartsLv
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PStabEq Formalism.MainNotions.G.KAat
  Formalism.L2.KerInert.SecondKernelProjection
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def RatUsed (D : D7) (Tw : TwForms D) : Prop :=
  ∀ u μ, DV.Used D μ → ∀ j, j < D.R.m → (Tw.fm u μ).KRat j
section One
variable {D : D7} {Tw : TwForms D} {u : D.what₂.Word} {μ : D.what₂.Tup} {w : D.what₂.places.Pl}
  {h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)} {Fl : Fills (D.gat u w h)} {Lv : Levels Fl}
def FillOK (μ : D.what₂.Tup) (Lv : Levels Fl) : Prop := ∀ j, D.R.m < j → Lv.comp j → Nonempty ((D.chTw u μ).cls j)
def fillOf (hF : FillOK μ Lv) : ∀ j, D.R.m < j → Lv.comp j → (D.chTw u μ).cls j := fun j hj a => (hF j hj a).some
structure LabHyp (I : CmpJIn Tw u μ w h Lv) : Prop where
  onCh : OnChain I
  chX : ∀ j hj, ChX (I.at' j hj).st
  fill : FillOK μ Lv
def labOf {I : CmpJIn Tw u μ w h Lv} (hI : LabHyp I) (fl_t : Fl.t = D.R.t) (fl_m : Fl.mm = D.R.m)
    (c0 : Formalism.L2.G.TwTie0.ClsAt0 D u μ w h Lv) (rat : ∀ j, j < D.R.m → (Tw.fm u μ).KRat j)
    (dgam : (D.chTw u μ).DGam ∣ (D.mem u).C.DGam) : LabIn I where
  onCh := hI.onCh
  chX := hI.chX
  fl_t := fl_t
  fl_m := fl_m
  c0 := c0
  fill := fillOf hI.fill
  rat := rat
  dgam := dgam
end One
section Built
variable {D : D7} {X0 : Formalism.L2.Herm.Herm0 D} {Tw : TwForms D} {u : D.what₂.Word} {μ : D.what₂.Tup} {w : D.what₂.places.Pl}
  {h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)} {Fl : Fills (D.gat u w h)} {Lv : Levels Fl}
structure ChartLocalForms {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
    {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P}
    (Fo : ∀ j (hj : j + 1 ≤ D.R.m), FormsIn M (j + 1) hj) (Lc : ∀ j (hj : j + 1 ≤ D.R.m), LocIn X0 u w h Lv j (Fo j hj).Ch) : Prop where
  sameU : ∀ j hj β, SameUlocJ hj ((Fo j hj).K β).lev ((Lc j hj).Uloc β)
  frRat : ∀ j hj β, FrRatJ ((Lc j hj).t β) (Lc j hj).B
  hypC : ∀ j hj β, HypTJC ((Lc j hj).t β)
variable (X0 u w h Lv) in

structure AtInM where
  Fo : ∀ j (hj : j + 1 ≤ D.R.m), FormsIn (D.fm u) (j + 1) hj
  Lc : ∀ j (hj : j + 1 ≤ D.R.m), LocIn X0 u w h Lv j (Fo j hj).Ch
def AtInM.I (Z : AtInM X0 u w h Lv) (Tw : TwForms D) (Gt : GatTies D) : CmpJIn Tw u D.what₂.mu0 w h Lv :=
  ⟨fun j hj => StepAt.ofMem (stepInOf hj (Z.Fo j hj) (Z.Lc j hj) (Gt.gat_pos u w h))⟩
end Built
section Rec
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : G.Inst D L} {Gl : G.LatInst D} {K : G.Consts} {Dx : DivX D} {cX : ExtraC}
  {ex : Extra D L hT Gi Gl K Dx cX}
end Rec
end GlobalTheory.Port
end
section
namespace GlobalTheory.Port
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ChartsLv
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.AgreeLv Formalism.MainNotions.G.KAat Formalism.MainNotions.G.ChartsLv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : G.Inst D L} {Gl : G.LatInst D} {K : G.Consts} {Dx : DivX D} {cX : ExtraC}
  {ex : Extra D L hT Gi Gl K Dx cX}
end GlobalTheory.Port
end
section
namespace GlobalTheory.Port
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ChartsLv
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Formalism.MainNotions.G.CmpJ
  Formalism.MainNotions.G.CmpJ.PStabEq Formalism.MainNotions.G.KAat Formalism.MainNotions.G.ChartsLv Formalism.MainNotions.G.CmpJ.AgreeLv
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X0 : Formalism.L2.Herm.Herm0 D} {u : D.what₂.Word} {w : D.what₂.places.Pl}
  {hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)}
  {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P}
structure SiteRest (Z : SiteD X0 u w hg M) (c : LatCmp D) : Prop where

  std : ∀ i hi, cT (sigD D : D.host.E →+* D.host.E) (reGL (rankN D (i + 1) hi) D.host.E (Z.S i hi).B).1 * gramN D (i + 1) hi *
    (reGL (rankN D (i + 1) hi) D.host.E (Z.S i hi).B).1 = 1

  psi : ∀ i hi β, UnitCharacterChartCompatibility hi ((Z.Fo i hi).K β).lev (c.embW u w hg) ((Z.S i hi).ψ β)

  chRat : ∀ i hi β cl, ∃ r : D.what₂.LL, D.what₂.embLL r = (((Z.Fo i hi).tw β).ch (((Z.Fo i hi).K β).y cl) : ℂ)
structure SiteGood (Z : SiteD X0 u w hg M) : Prop where
  siteGood_prime_torsion : ∀ i hi, ¬ D.what₂.places.resChar w ∣ (Z.Fo i hi).T
  bad_p : ∀ i hi, ∀ w' ∈ (Z.Fo i hi).bad, ((D.what₂.places.resChar w : ℕ) : 𝓞 D.host.F) ∉ w'.asIdeal
  ok : ∀ i hi, (Z.Fo i hi).okW w
section Rec
variable {L : SizeData₂ D} {hT : GatTies D} {Gi : G.Inst D L} {Gl : G.LatInst D} {Kc : G.Consts} {Dx : DivX D} {cX : ExtraC}
  {ex : Extra D L hT Gi Gl Kc Dx cX}
end Rec
end GlobalTheory.Port
end
section
namespace GlobalTheory.Port
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.BasicNotions Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.AgreeLv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X0 : Formalism.L2.Herm.Herm0 D) (u : D.what₂.Word) (w : D.what₂.places.Pl)
  (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
  {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {i : ℕ} {hi : i + 1 ≤ D.R.m}
def ChartBaseLatticeEqSelfDualAtP (Fo : FormsIn M (i + 1) hi) (p : ℕ) : Prop :=
  ∀ β (w' : HeightOneSpectrum (𝓞 D.host.F)), ((p : ℕ) : 𝓞 D.host.F) ∈ w'.asIdeal →
    Formalism.L2.Herm.locL w' (lbOf Fo β) = Formalism.L2.Herm.locL w' (Formalism.L2.Herm.crdLat (D.sp.X (i + 1)) (D.sp.X (i + 1)).L0)
end GlobalTheory.Port
end
section
namespace GlobalTheory.Port
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.BasicNotions Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.AgreeLv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
open Classical in
set_option maxHeartbeats 2000000 in

def stMem (F : FormsTiedSym D u Ch chOf) (i : ℕ) (hi : i ≤ D.R.m) : GlobalTheory.TwU.StepCharts (D.mem u).C i hi :=
  if h : i = 0 ∨ i = D.R.m then
    ⟨(D.mem u).A.T, badG D, (F.val i hi h).eY, Unit, chU u i, clsCrd D u i hi, oneChart (F.cls i hi h)⟩
  else
    ⟨(D.mem u).A.T, badG D, F.eYC i (by omega) (by omega), Ch i, chOf i, fun c => clsCrd D u i hi c, F.ch i (by omega) (by omega)⟩
end GlobalTheory.Port
end
end


