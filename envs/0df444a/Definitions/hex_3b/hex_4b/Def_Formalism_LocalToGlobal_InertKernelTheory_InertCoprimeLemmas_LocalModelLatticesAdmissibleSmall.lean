-- Prove2me | Definitions.hex_3b.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalModelLatticesAdmissibleSmall
-- name    : Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalModelLatticesAdmissibleSmall
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:45:12.285583+00:00
-- url     : https://prove2.me/theorems/3b4b9c20-f751-5acd-ad9d-117a06519c93
-- title:
--   Local Model Lattices Admissible Small
-- statement:
--   Definitions and structural lemmas for Local Model Lattices Admissible Small, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalModelLatticesAdmissibleSmall.lean

import Definitions.hex_c6.hex_88.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepAdmRec
import Definitions.hex_2a.hex_94.Def_Formalism_LocalToGlobal_InertKernelTheory_ScalG
import Definitions.hex_e3.hex_a1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepLt
import Definitions.hex_46.hex_a6.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FrecAt
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Theorems.hex_38.hex_03.Thm_Formalism_ELL_VeluCoordinateMaps_mem
import Theorems.hex_b2.hex_f0.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_smul
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_6e.hex_3b.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_smul
import Theorems.hex_f3.hex_36.Thm_Formalism_L2_Th1_E_TransW_Sim_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_be.hex_76.Thm_Formalism_MainNotions_OrbitPlaces_KG_loc
import Theorems.hex_13.hex_73.Thm_Formalism_MainNotions_OrbitPlaces_VGe_smul
import Theorems.hex_e2.hex_19.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_smul
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_fc.hex_e3.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_symm
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.UG Formalism.L2.GlobalTheoryTheory.Comp
open scoped TensorProduct
namespace Formalism.L2.KerInert.AdmGA
section Gen
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E]
def OK (sp : Spaces R F E) {N : ℕ} (J : Matrix (Fin N) (Fin N) E) (a : 𝓞 E) (Lb : Submodule (𝓞 E) (Fin N → E))
    (y : GL (Fin N) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) : Prop :=
  Even N ∧ (∃ co, Formalism.L2.PairingIndexBounds.F.IsOrthCo (sp.cm.sig : E →+* E) J co) ∧
    (∀ M : Submodule (𝓞 E) (Fin N → E), IsLat M → IsLat (dl sp.cm.sig J M)) ∧ IsLat Lb ∧
    IsLat (Formalism.L2.PairingIndexBounds.F.compan (sp := sp) J a Lb) ∧
    dl sp.cm.sig J (Formalism.L2.PairingIndexBounds.F.compan (sp := sp) J a Lb) = Formalism.L2.PairingIndexBounds.F.compan (sp := sp) J a Lb ∧
    y ∈ UPts sp.cm.sig J (FiniteAdeleRing (𝓞 F) F)
end Gen
section Charts
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.PairingIndexBounds.F
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {p : ℕ} [Fact p.Prime] {X : Sys p} {D : D7}
def ChartOK (cp : ChartPts X D) (a : 𝓞 D.host.E) (j : ℕ) (La : X.Lt j) : Prop :=
  OK D.sp (cp.J j La) a (cp.Lb j La) (cp.y j La)
end Charts
section At
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.MainNotions.G.CmpJ Formalism.L2.Forms
open Formalism.L2.KerInert.SecondKernelInstances Formalism.L2.PairingIndexBounds.F
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word} {w : D.what₂.places.Pl} {h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)}
  [Fact (D.what₂.places.resChar w).Prime] {Fl : Fills (D.gat u w h)} {Lv : Levels Fl} (Ch : Chain Lv)
  (std : ∀ v, Std (D.what₂.places.resChar w) ((D.gat u w h).P.n' v) (D.gat u w h).P.m Fl.t Fl.mm Fl.c (D.gat u w h).P.r
    (Fl.TT v) (Fl.a v) (Fl.b v) ((D.gat u w h).P.lam0 v) (Fl.w v))
  (vp : (D.gat u w h).O) (unif : Irreducible vp) (eO : ℕ)
  (eO_spec : Associated ((D.what₂.places.resChar w : ℕ) : (D.gat u w h).O) (vp ^ eO)) (dG : ℕ → ℕ)
  (dG_spec : ∀ j ≤ Fl.mm, ∀ (c : Lv.comp j) (L : (Fl.Pj j).Tup), (Fl.Pj j).IsLatTup L →
    padicValNat (D.what₂.places.resChar w) (Nat.card {γ : (Lv.lev j c).Γ // (Lv.lev j c).smul γ L = L}) ≤ dG j)
  (om : ∀ v, OmBasis (D.what₂.places.resChar w) ((D.gat u w h).P.n' v))
  {μ : D.what₂.Tup} {Tw : TwForms D} (I : CmpJIn Tw u μ w h Lv)
section Unfold
variable {n0 : ℕ} (A0 : LocAt D.host.F D.host.E n0 (D.gat u w h)) (J0 : Matrix (Fin n0) (Fin n0) D.host.E)
  (Lb0 : Submodule (𝓞 D.host.E) (Fin n0 → D.host.E))
  (Uloc0 : ∀ v : HeightOneSpectrum (𝓞 D.host.F), Subgroup (GL (Fin n0) (D.host.E ⊗[D.host.F] v.adicCompletion D.host.F)))
end Unfold
def OrthTieAt (L0 : Lev0Data D u w h) : Prop :=
  (∃ co, IsOrthCo (D.sp.cm.sig : D.host.E →+* D.host.E) L0.J co) ∧
    ∀ i (hi : i + 1 ≤ D.R.m), ∃ co, IsOrthCo (D.sp.cm.sig : D.host.E →+* D.host.E) (Formalism.L2.Forms.gramN D (i + 1) hi) co
def DualTieAt (L0 : Lev0Data D u w h) : Prop :=
  (∀ M : Submodule (𝓞 D.host.E) (Fin (D.R.N 0) → D.host.E), IsLat M → IsLat (dl D.sp.cm.sig L0.J M)) ∧
    ∀ i (hi : i + 1 ≤ D.R.m) (M : Submodule (𝓞 D.host.E) (Fin (D.R.N (i + 1)) → D.host.E)),
      IsLat M → IsLat (dl D.sp.cm.sig (Formalism.L2.Forms.gramN D (i + 1) hi) M)
def ATieAt (L0 : Lev0Data D u w h) (a : 𝓞 D.host.E) : Prop :=
  (IsLat L0.Lb ∧ IsLat (compan (sp := D.sp) L0.J a L0.Lb) ∧
      dl D.sp.cm.sig L0.J (compan (sp := D.sp) L0.J a L0.Lb) = compan (sp := D.sp) L0.J a L0.Lb) ∧
    ∀ i (hi : i + 1 ≤ D.R.m) (β : (I.at' i hi).st.Ch),
      IsLat ((I.at' i hi).st.K β).lev.Lb ∧
      IsLat (compan (sp := D.sp) (Formalism.L2.Forms.gramN D (i + 1) hi) a ((I.at' i hi).st.K β).lev.Lb) ∧
      dl D.sp.cm.sig (Formalism.L2.Forms.gramN D (i + 1) hi) (compan (sp := D.sp) (Formalism.L2.Forms.gramN D (i + 1) hi) a ((I.at' i hi).st.K β).lev.Lb) =
        compan (sp := D.sp) (Formalism.L2.Forms.gramN D (i + 1) hi) a ((I.at' i hi).st.K β).lev.Lb
def UnitTieAt (L0 : Lev0Data D u w h) : Prop :=
  (∀ La : (sysAt Ch std vp unif eO eO_spec dG dG_spec om).Lt 0, ((sysAt Ch std vp unif eO eO_spec dG dG_spec om).Pj 0).IsLatTup La.2 →
    ∃ x, L0.A.IsPt La.1 (basesAt Ch std vp unif eO eO_spec dG dG_spec om 0 La.2) x ∧
      x ∈ UPts (sigD D) L0.J (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) ∧
    ∀ i (hi : i + 1 ≤ D.R.m) (La : (sysAt Ch std vp unif eO eO_spec dG dG_spec om).Lt (i + 1)), ((sysAt Ch std vp unif eO eO_spec dG dG_spec om).Pj (i + 1)).IsLatTup La.2 →
      ∃ x, ((I.at' i hi).st.loc ((I.at' i hi).st.eC.symm La.1).1).IsPt ((I.at' i hi).st.eC.symm La.1).2 (basesAt Ch std vp unif eO eO_spec dG dG_spec om (i + 1) La.2) x ∧
        x ∈ UPts (sigD D) (Formalism.L2.Forms.gramN D (i + 1) hi) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)
def FillTieAt (a : 𝓞 D.host.E) : Prop :=
  ∀ i, ¬ i + 1 ≤ D.R.m →
    OK D.sp (1 : Matrix (Fin (((sysAt Ch std vp unif eO eO_spec dG dG_spec om).Pj (i + 1)).m + 1)) (Fin (((sysAt Ch std vp unif eO eO_spec dG dG_spec om).Pj (i + 1)).m + 1)) D.host.E) a
      (Submodule.span (𝓞 D.host.E) (Set.range fun k => Pi.single k (1 : D.host.E))) 1
def LocalModelLatticesAdmissible : Prop :=
  ∀ (hfin : ∀ j c, ((sysAt Ch std vp unif eO eO_spec dG dG_spec om).Lv.lev j c).FinClasses) (L0 : Lev0Data D u w h)
    (a : 𝓞 D.host.E) (bad : Finset (HeightOneSpectrum (𝓞 D.host.F))),
    OrthTieAt L0 → DualTieAt L0 → ATieAt I L0 a → UnitTieAt Ch std vp unif eO eO_spec dG dG_spec om I L0 →
    FillTieAt Ch std vp unif eO eO_spec dG dG_spec om a →
    Formalism.L2.KerInert.KG.AdmG (sysAt Ch std vp unif eO eO_spec dG dG_spec om) hfin D (fdAtL Ch std vp unif eO eO_spec dG dG_spec om I L0 a bad)
def LocalModelLatticesAdmissibleSmall : Prop :=
  ∀ (hfin : ∀ j c, ((sysAt Ch std vp unif eO eO_spec dG dG_spec om).Lv.lev j c).FinClasses) (L0 : Lev0Data D u w h)
    (a : 𝓞 D.host.E) (bad : Finset (HeightOneSpectrum (𝓞 D.host.F))),
    Fl.mm ≤ D.R.m →
    OrthTieAt L0 → DualTieAt L0 → ATieAt I L0 a → UnitTieAt Ch std vp unif eO eO_spec dG dG_spec om I L0 →
    Formalism.L2.KerInert.RepLt.AdmGLt (sysAt Ch std vp unif eO eO_spec dG dG_spec om) hfin D (fdAtL Ch std vp unif eO eO_spec dG dG_spec om I L0 a bad)
end At
end Formalism.L2.KerInert.AdmGA


