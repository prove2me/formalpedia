-- Prove2me | Definitions.hex_56.hex_d6.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_BasesAt
-- name    : Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_BasesAt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:53:55.351653+00:00
-- url     : https://prove2.me/theorems/56d68487-6963-549d-b6f6-fdcd14897b52
-- title:
--   Bases At
-- statement:
--   Definitions and structural lemmas for Bases At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/OrthogonalChartLevels/BasesAt.lean

import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_e7.hex_34.Def_Formalism_LocalToGlobal_InertKernelTheory_SecondKernelEntrywiseLastLevel
import Definitions.hex_f5.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison
import Theorems.hex_b2.hex_f0.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_smul
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_05.hex_3b.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_reindex
import Theorems.hex_be.hex_76.Thm_Formalism_MainNotions_OrbitPlaces_KG_loc
import Theorems.hex_13.hex_73.Thm_Formalism_MainNotions_OrbitPlaces_VGe_smul
import Theorems.hex_e2.hex_19.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_smul
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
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
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.MainNotions.G.CmpJ
open Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelInstances
open scoped TensorProduct
namespace Formalism.L2.PairingIndexBounds.F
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
  {n0 : ℕ} (A0 : LocAt D.host.F D.host.E n0 (D.gat u w h)) (J0 : Matrix (Fin n0) (Fin n0) D.host.E)
  (Lb0 : Submodule (𝓞 D.host.E) (Fin n0 → D.host.E))
  (Uloc0 : ∀ v : HeightOneSpectrum (𝓞 D.host.F), Subgroup (GL (Fin n0) (D.host.E ⊗[D.host.F] v.adicCompletion D.host.F)))
def basesAt (j : ℕ) (Lt : ((sysAt Ch std vp unif eO eO_spec dG dG_spec om).Pj j).Tup) (v : (sysAt Ch std vp unif eO eO_spec dG dG_spec om).Pl) :
    GL (Fin (((sysAt Ch std vp unif eO eO_spec dG dG_spec om).Pj j).m + 1)) ((sysAt Ch std vp unif eO eO_spec dG dG_spec om).G.P.Qq v) :=
  Classical.epsilon fun g => (sysAt Ch std vp unif eO eO_spec dG dG_spec om).latAt v j Lt =
    colSpan ((sysAt Ch std vp unif eO eO_spec dG dG_spec om).G.P.W v) (g : Matrix _ _ _)
def reGL {R : Type} [CommRing R] {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (e : m ≃ n) : GL m R →* GL n R :=
  Units.map (Matrix.reindexAlgEquiv R R e : Matrix m m R ≃ₐ[R] Matrix n n R).toMonoidHom
structure PtCh (n : ℕ) (X : Sys (D.what₂.places.resChar w)) where
  J : Matrix (Fin n) (Fin n) D.host.E
  Lb : Submodule (𝓞 D.host.E) (Fin n → D.host.E)
  Uloc : ∀ v : HeightOneSpectrum (𝓞 D.host.F), Subgroup (GL (Fin n) (D.host.E ⊗[D.host.F] v.adicCompletion D.host.F))
  y : GL (Fin n) (D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F)
  B : GL (Fin n) D.host.E
  iw : ∀ v : X.Pl, D.host.E →+* X.G.P.Qq v
def chAt : ∀ j, (sysAt Ch std vp unif eO eO_spec dG dG_spec om).Lt j → PtCh (D := D) (w := w) (((sysAt Ch std vp unif eO eO_spec dG dG_spec om).Pj j).m + 1) (sysAt Ch std vp unif eO eO_spec dG dG_spec om)
  | 0, La =>
    { J := J0.reindex (finCongr A0.rk.symm) (finCongr A0.rk.symm)
      Lb := Lb0.map (((reE (E := D.host.E) (n := ((sysAt Ch std vp unif eO eO_spec dG dG_spec om).Pj 0).m + 1) (by exact A0.rk.symm) : _ ≃ₗ[D.host.E] _) : _ →ₗ[D.host.E] _).restrictScalars (𝓞 D.host.E))
      Uloc := fun v => (Uloc0 v).map (reGL (finCongr A0.rk.symm))
      y := reGL (finCongr A0.rk.symm) (Classical.epsilon fun x => A0.IsPt La.1 (basesAt Ch std vp unif eO eO_spec dG dG_spec om 0 La.2) x ∧
        x ∈ Formalism.UG.UPts (sigD D) J0 (FiniteAdeleRing (𝓞 D.host.F) D.host.F))
      B := reGL (finCongr A0.rk.symm) A0.B
      iw := A0.iw }
  | i + 1, La =>
    if hi : i + 1 ≤ D.R.m then
      { J := (gramN D (i + 1) hi).reindex (finCongr ((I.at' i hi).st.loc ((I.at' i hi).st.eC.symm La.1).1).rk.symm)
            (finCongr ((I.at' i hi).st.loc ((I.at' i hi).st.eC.symm La.1).1).rk.symm)
        Lb := ((I.at' i hi).st.K ((I.at' i hi).st.eC.symm La.1).1).lev.Lb.map
          (((reE (E := D.host.E) (n := ((sysAt Ch std vp unif eO eO_spec dG dG_spec om).Pj (i + 1)).m + 1) (by exact ((I.at' i hi).st.loc ((I.at' i hi).st.eC.symm La.1).1).rk.symm) : _ ≃ₗ[D.host.E] _) :
            _ →ₗ[D.host.E] _).restrictScalars (𝓞 D.host.E))
        Uloc := fun v => (((I.at' i hi).st.K ((I.at' i hi).st.eC.symm La.1).1).lev.Uloc v).map
          (reGL (finCongr ((I.at' i hi).st.loc ((I.at' i hi).st.eC.symm La.1).1).rk.symm))
        y := reGL (finCongr ((I.at' i hi).st.loc ((I.at' i hi).st.eC.symm La.1).1).rk.symm)
          (Classical.epsilon fun x => ((I.at' i hi).st.loc ((I.at' i hi).st.eC.symm La.1).1).IsPt ((I.at' i hi).st.eC.symm La.1).2
            (basesAt Ch std vp unif eO eO_spec dG dG_spec om (i + 1) La.2) x ∧
            x ∈ Formalism.UG.UPts (sigD D) (gramN D (i + 1) hi) (FiniteAdeleRing (𝓞 D.host.F) D.host.F))
        B := reGL (finCongr ((I.at' i hi).st.loc ((I.at' i hi).st.eC.symm La.1).1).rk.symm)
          ((I.at' i hi).st.loc ((I.at' i hi).st.eC.symm La.1).1).B
        iw := ((I.at' i hi).st.loc ((I.at' i hi).st.eC.symm La.1).1).iw }
    else
      { J := 1, Lb := Submodule.span (𝓞 D.host.E) (Set.range fun k => Pi.single k (1 : D.host.E)), Uloc := fun _ => ⊤, y := 1, B := 1,
        iw := A0.iw }
def cpAt : ChartPts (sysAt Ch std vp unif eO eO_spec dG dG_spec om) D where
  N := fun j _ => ((sysAt Ch std vp unif eO eO_spec dG dG_spec om).Pj j).m + 1
  hk := fun _ _ => rfl
  J := fun j La => (chAt Ch std vp unif eO eO_spec dG dG_spec om I A0 J0 Lb0 Uloc0 j La).J
  Lb := fun j La => (chAt Ch std vp unif eO eO_spec dG dG_spec om I A0 J0 Lb0 Uloc0 j La).Lb
  Uloc := fun j La => (chAt Ch std vp unif eO eO_spec dG dG_spec om I A0 J0 Lb0 Uloc0 j La).Uloc
  y := fun j La => (chAt Ch std vp unif eO eO_spec dG dG_spec om I A0 J0 Lb0 Uloc0 j La).y
  B := fun j La => (chAt Ch std vp unif eO eO_spec dG dG_spec om I A0 J0 Lb0 Uloc0 j La).B
  iw := fun j La => (chAt Ch std vp unif eO eO_spec dG dG_spec om I A0 J0 Lb0 Uloc0 j La).iw
def fdAt (a : 𝓞 D.host.E) (bad : Finset (HeightOneSpectrum (𝓞 D.host.F))) : FData (sysAt Ch std vp unif eO eO_spec dG dG_spec om) D :=
  fdOfCharts (cpAt Ch std vp unif eO eO_spec dG dG_spec om I A0 J0 Lb0 Uloc0) a bad
end Formalism.L2.PairingIndexBounds.F


