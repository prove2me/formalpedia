-- Prove2me | Definitions.hex_c6.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ExistsIsCGBases
-- name    : Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ExistsIsCGBases
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:12:12.507527+00:00
-- url     : https://prove2.me/theorems/c654f998-8748-5f86-9598-4a8243f4b339
-- title:
--   Exists Is CGBases
-- statement:
--   Definitions and structural lemmas for Exists Is CGBases, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartedClasses/ExistsIsCGBases.lean

import Definitions.hex_e1.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_OrbitOfPts
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_d3.hex_6e.Thm_Formalism_FG_FormalGroupCoefficients_inj
import Theorems.hex_b2.hex_f0.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_smul
import Theorems.hex_f6.hex_b9.Thm_Formalism_L2_G_Cmp_CmpMaps_inj
import Theorems.hex_6a.hex_e5.Thm_Formalism_L2_G_ptEx_of
import Theorems.hex_15.hex_f3.Thm_Formalism_L2_Herm_HermTied_cls_nonempty
import Theorems.hex_e6.hex_14.Thm_Formalism_LT_LTL_stab
import Theorems.hex_6c.hex_e2.Thm_Formalism_MainNotions_G_CmpJ_CmpUpMu_inj
import Theorems.hex_c7.hex_ba.Thm_Formalism_MainNotions_G_CmpJ_PStabEq_card_eq
import Theorems.hex_e2.hex_04.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_int
import Theorems.hex_9c.hex_9c.Thm_Formalism_MainNotions_G_KAat_pt_smul
import Theorems.hex_be.hex_76.Thm_Formalism_MainNotions_OrbitPlaces_KG_loc
import Theorems.hex_13.hex_73.Thm_Formalism_MainNotions_OrbitPlaces_VGe_smul
import Theorems.hex_e2.hex_19.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_smul
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_87.hex_82.Thm_PI_TOW_LiftW_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.G.KAat
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Formalism.MainNotions.G.CmpJ
  Formalism.MainNotions.G.CmpJ.PStabEq
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {p : ℕ}
  {i : ℕ} {hi : i ≤ D.R.m} {G : GAtP p} (S : StepIn M i hi G)
structure ChX : Prop where
  hypC : ∀ β, LocHypC (S.K β).lev (S.loc β)
  inj : ∀ β a, Function.Injective ((S.loc β).gamI a)
  onto : ∀ β a, GamOnto (S.K β).lev (S.loc β) a
  cinj : ∀ β, CompInj (S.K β).lev (S.loc β)
def IsCG (a : G.comp) (L : G.P.Tup) (c : C.cls i) (γ₀ : GL (Fin (D.R.N i)) D.host.E) : Prop :=
  ∃ (β : S.Ch) (a0 : S.cmpt β) (hc : S.chOf c = β) (g : ∀ v, GL (Fin (G.P.m + 1)) (G.P.Qq v)) (κ₀ : (S.K β).lev.U),
    S.eC ⟨β, a0⟩ = a ∧
    (∀ v, L v = colSpan (G.P.W v) (g v : Matrix (Fin (G.P.m + 1)) (Fin (G.P.m + 1)) (G.P.Qq v))) ∧
    γ₀ ∈ UJ (sigD D : D.host.E →+* D.host.E) (gramN D i hi) ∧
    (S.loc β).IsPt a0 g
      (bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) γ₀ * ((S.K β).y ⟨c, hc⟩).1 * κ₀.1)
variable {S} {e : D.what₂.LL →+* G.Kf}
theorem exists_isCG_bases (H : ∀ β, S.Core e β) (a : G.comp) (L : G.P.Tup) (g : ∀ v, GL (Fin (G.P.m + 1)) (G.P.Qq v))
    (hL : ∀ v, L v = colSpan (G.P.W v) (g v : Matrix (Fin (G.P.m + 1)) (Fin (G.P.m + 1)) (G.P.Qq v))) :
    ∃ c γ₀, IsCG S a L c γ₀ := by
  obtain ⟨⟨β, a0⟩, rfl⟩ := S.eC.surjective a
  obtain ⟨c, γ₀, κ₀, hγ₀, hpt⟩ := ptEx_of (H β).good (S.K β).lev (S.K β).y (S.K β).y_bij.2 a0 g
  exact ⟨c.1, γ₀, β, a0, c.2, g, κ₀, rfl, hL, hγ₀, hpt⟩
theorem IsCG.smul (H : ∀ β, S.Core e β) {β : S.Ch} {a0 : S.cmpt β} {L : G.P.Tup} {c : C.cls i}
    {γ₀ : GL (Fin (D.R.N i)) D.host.E} (h : IsCG S (S.eC ⟨β, a0⟩) L c γ₀) (γ : (G.lev (S.eC ⟨β, a0⟩)).Γ) :
    IsCG S (S.eC ⟨β, a0⟩) ((G.lev (S.eC ⟨β, a0⟩)).smul γ L) c ((S.loc β).gamI a0 γ * γ₀) := by
  obtain ⟨β', a0', hc, g, κ₀, ha', hL, hγ, hpt⟩ := h
  obtain ⟨rfl, hh⟩ := Sigma.mk.inj_iff.1 (S.eC.injective ha')
  obtain rfl := eq_of_heq hh
  obtain ⟨κ₁, h1⟩ := pt_smul (H β').good (H β').actB (H β').gam a0' g _ γ₀ κ₀ hpt γ
  exact ⟨β', a0', hc, _, κ₁, rfl, fun v => smul_colSpan (G := S.charts.gat β') a0' γ L g hL v,
    Subgroup.mul_mem _ ((H β').gamU a0' γ) hγ, h1⟩
theorem IsCG.card (H : ∀ β, S.Core e β) (X : ChX S) {a : G.comp} {L : G.P.Tup} {c : C.cls i}
    {γ₀ : GL (Fin (D.R.N i)) D.host.E} (h : IsCG S a L c γ₀) :
    Nat.card (C.stab i c) = Nat.card {γ : (G.lev a).Γ // (G.lev a).smul γ L = L} := by
  obtain ⟨β, a0, hc, g, κ₀, rfl, hL, hγ, hpt⟩ := h
  exact card_eq (H β).good (H β).int (H β).hypP (X.hypC β) (H β).bad_p (H β).actB (H β).gam (H β).gamU a0 (X.inj β a0) (X.onto β a0) L g hL
    (S.K β).y (S.K β).stabI (S.K β).stabI_inj (S.K β).stabI_range ⟨c, hc⟩ γ₀ hγ κ₀ hpt
theorem cls_nonempty (H : ∀ β, S.Core e β) (a : G.comp) : Nonempty (C.cls i) := by
  obtain ⟨c, -, -⟩ := exists_isCG_bases H a (fun v => colSpan (G.P.W v) ((1 : GL (Fin (G.P.m + 1)) (G.P.Qq v)) :
    Matrix (Fin (G.P.m + 1)) (Fin (G.P.m + 1)) (G.P.Qq v))) (fun _ => 1) fun _ => rfl
  exact ⟨c⟩
def cg (H : ∀ β, S.Core e β) (a : G.comp) (L : G.P.Tup) : C.cls i × GL (Fin (D.R.N i)) D.host.E :=
  @Classical.epsilon _ ((cls_nonempty H a).map fun c => (c, 1)) fun q => IsCG S a L q.1 q.2
def clsOf (H : ∀ β, S.Core e β) (a : G.comp) (L : G.P.Tup) : C.cls i := (cg H a L).1
def gam0 (H : ∀ β, S.Core e β) (a : G.comp) (L : G.P.Tup) : GL (Fin (D.R.N i)) D.host.E := (cg H a L).2
end Formalism.MainNotions.G.KAat
end


