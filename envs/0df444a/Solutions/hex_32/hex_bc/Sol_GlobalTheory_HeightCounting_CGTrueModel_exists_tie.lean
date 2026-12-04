-- Prove2me | solution 1 for GlobalTheory.HeightCounting.CGTrueModel.exists_tie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:07:39.89538+00:00
-- url     : https://prove2.me/submissions/9577725c-b1ac-434e-af13-320abab1e42d

import Mathlib
import Definitions.hex_c2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CGTrue
import Definitions.hex_f0.hex_85.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSteinberg_c89f3f0c88ae6baa
import Definitions.hex_6f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostEtaTildeCharacterExists
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIdeleSndSelf
import Definitions.hex_af.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqOfMapEq
import Definitions.hex_0a.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotIsobaricRigid
import Definitions.hex_b2.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotNonemptyZero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.CGTrueModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.CuspRep NumberField IsDedekindDomain
open GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil ValuativeRel
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.RowTie.Model
set_option maxHeartbeats 2000000
namespace GlobalTheory.HeightCounting.CGTrueModel
theorem _root_.solution (D : D7) (hE : IsEmpty D.nd.Loc) :
    ∃ D' : D7, IsEmpty D'.nd.Loc ∧ Nonempty (GlobalTheory.RowTie.WDTie D'.nd D'.naut) := by
  have : IsEmpty (ndLab D.nd D.nd.lab D.nd.lab_monic).Loc := hE
  let γ : Fin 2 → PlE D.host → G D.host.E D.nd.Om := fun k => Function.extend (D.naut.plGw k) (D.ntypes.tg k) fun _ => 1
  have hγ : ∀ k v, γ k (D.naut.plGw k v) = D.ntypes.tg k v := fun k v => (D.naut.plGw_inj k).extend_apply _ _ v
  let A := wdAut (ndLab D.nd D.nd.lab D.nd.lab_monic) D.naut D.ntypes.teichC γ
  refine ⟨setAut D hE D.nd.lab D.nd.lab_monic A (emptyBC hE A) D.ntypes.tg_mem D.ntypes.tg_gen (fun k v L hL => ?_), hE,
    ⟨tie (ndLab D.nd D.nd.lab D.nd.lab_monic) D.naut D.ntypes.teichC γ⟩⟩
  have : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
  have := WD.inePol_eq_of_natDegree_lab (D.ntypes.teichC k) (γ k (D.naut.plGw k v)) L hL
  exact (congrArg (WD.inePol L) (hγ k v).symm).trans this
end GlobalTheory.HeightCounting.CGTrueModel
