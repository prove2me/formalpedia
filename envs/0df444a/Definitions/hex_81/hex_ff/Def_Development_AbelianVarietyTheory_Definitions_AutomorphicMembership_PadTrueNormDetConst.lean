-- Prove2me | Definitions.hex_81.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PadTrueNormDetConst
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PadTrueNormDetConst
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:08:33.157489+00:00
-- url     : https://prove2.me/theorems/81ffb55c-5c0c-563a-9967-9d248b158eff
-- title:
--   Pad True Norm Det Const
-- statement:
--   Definitions and structural lemmas for Pad True Norm Det Const, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/PadTrueNormDetConst.lean

import Mathlib
import Definitions.hex_f8.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AmpleOnAbelianBase
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DegFrame
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdmissibleRepresentationFactorisation
import Definitions.hex_87.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NormDetAtConstOfPlacewise
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_07.hex_2a.Thm_GlobalTheory_ShFam_Pad_numL_X_pow
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_a5.hex_a3.Thm_ReciprocityTheory_L2DbarEstimates_I_polar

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
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.TrueGeo
namespace GlobalTheory.ShFam.Pad
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} (s : FinalTheorems S κ) (Φ : s.Flag)
  {C : CxSt D.what₂.LL} (hm : ∀ k, Mets (Φ.C k) C)
  (jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ))
  (hj : ∀ (p : ℕ) [Fact p.Prime] (la : PlL D p), JcPin D p la (jC p la)) (hA : AdmEx S κ) {ng : NgPkg}
def padTrue (L : LocSt D N j ng) (G : GlobSt fun p => (L.loc p).Mdl) : PadPkg D N j s.Comp jC ng :=
  padAt s L G (admissible_representation_factorisation S κ jC hj hA) (flatSt s Φ hm) (arIn s Φ hm)
variable (L : LocSt D N j ng) (G : GlobSt fun p => (L.loc p).Mdl)
theorem padTrue_arDeg : (padTrue s Φ hm jC hj hA L G).arDeg = (arIn s Φ hm).arDeg := rfl
section Prime
open PadPkg (md)
variable {p : ℕ} [Fact p.Prime] {la : PlL D p}
def padTrue_mp (p : ℕ) [Fact p.Prime] (la : PlL D p) :
    (padTrue s Φ hm jC hj hA L G).Mp p la ≃ AdmPl S κ jC hj p la :=
  mpEquiv s L G (admissible_representation_factorisation S κ jC hj hA) (flatSt s Φ hm) (arIn s Φ hm) p la
def padTrue_crv (z : (padTrue s Φ hm jC hj hA L G).Mp p la) :
    (padTrue s Φ hm jC hj hA L G).CurveM p la z ≃ Crv (padTrue_mp s Φ hm jC hj hA L G p la z) where
  toFun c := c.2
  invFun c := ⟨Fact.out, c⟩
  left_inv _ := rfl
  right_inv _ := rfl
example (z : (padTrue s Φ hm jC hj hA L G).Mp p la) :
    (md (padTrue s Φ hm jC hj hA L G) p la z).Z.dim = Formalism.DegreeFormula.dimFl D.what₂.Tau N + 1 := rfl
end Prime
example (T : Finset ℕ) (R : ℝ) (x : DV.Rt D.what₂.Tau N) :
    (padTrue s Φ hm jC hj hA L G).arDeg T R (MvPolynomial.X x ^ (Formalism.DegreeFormula.dimFl D.what₂.Tau N + 1)) =
      ∑ k, polar (fun w => (adlOf (Φ.C k) (hm k) w).arTop) (Multiset.replicate (Formalism.DegreeFormula.dimFl D.what₂.Tau N + 1)
        (rootSym S.Dw (ArIn.ind T) (some R) (DV.tauEmb D x.1) x.2)) := by
  rw [padTrue_arDeg, ArIn.arDeg, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  change numL _ _ (MvPolynomial.rename _ _) = _
  rw [map_pow, MvPolynomial.rename_X, numL_X_pow]
  rfl
example (T : Finset ℕ) (R : ℝ) : (padTrue s Φ hm jC hj hA L G).arDeg T R 1 = 0 :=
  (arIn s Φ hm).arDeg_homog T R 1 0 (Nat.succ_ne_zero _).symm (MvPolynomial.isHomogeneous_one _ _)
end GlobalTheory.ShFam.Pad


