-- Prove2me | Definitions.hex_c4.hex_03.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutCptCopy
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutCptCopy
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T12:17:40.026883+00:00
-- url     : https://prove2.me/theorems/c40361a5-5381-5bba-8c4a-8ea899eabd48
-- title:
--   Cut Cpt Copy
-- statement:
--   Definitions and structural lemmas for Cut Cpt Copy, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutCptCopy.lean

import Definitions.hex_f7.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimENFMain
import Definitions.hex_6f.hex_e1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermDone
import Definitions.hex_b6.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopFormDone
import Definitions.hex_09.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPairPtw
import Definitions.hex_1b.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPolAll
import Definitions.hex_ed.hex_79.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopPtw
import Definitions.hex_e1.hex_63.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModuleFormPosCompactSupport
import Definitions.hex_06.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VectorIsomorphismCompactSupport
import Definitions.hex_e6.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SizeStandardCompact
import Definitions.hex_2d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsNormBoundThreeFamilies
import Theorems.hex_43.hex_1d.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_const
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_02.hex_11.Thm_Formalism_FourierDecayAlt_P_CutBP_block_growth_bound_of_compact_coef
import Theorems.hex_d1.hex_cd.Thm_Formalism_FourierDecayAlt_P_CutBP_germ_truncation_positive
import Theorems.hex_ae.hex_84.Thm_Formalism_FourierDecayAlt_P_CutBP_glGram
import Theorems.hex_43.hex_7b.Thm_Formalism_FourierDecayAlt_P_CutBP_nFTopFormAll_of_ptw
import Theorems.hex_7c.hex_78.Thm_Formalism_FourierDecayAlt_P_CutBP_nfPolFormAll_of_top
import Theorems.hex_5e.hex_bd.Thm_Formalism_FourierDecayAlt_P_CutBP_posAt_of_cpt
import Theorems.hex_6b.hex_2f.Thm_Formalism_FourierDecayAlt_P_CutBP_thmBpAt_main4
import Theorems.hex_74.hex_e7.Thm_Formalism_FourierDecayAlt_P_CutBP_top_identity_of_domination_limits
import Theorems.hex_07.hex_a1.Thm_Formalism_FourierDecayAlt_P_CutBP_truncated_limit_positivity_holds
import Theorems.hex_67.hex_1a.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_const
import Theorems.hex_e7.hex_52.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_const
import Theorems.hex_3d.hex_88.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_const
import Theorems.hex_d9.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPolyS_const
import Theorems.hex_1c.hex_ca.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_const
import Theorems.hex_e9.hex_87.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_const
import Theorems.hex_9b.hex_22.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_const
import Theorems.hex_36.hex_79.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_const
import Theorems.hex_8e.hex_25.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_ci
import Theorems.hex_5f.hex_20.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_const
import Theorems.hex_a3.hex_0e.Thm_Formalism_FourierDecayAlt_P_TBBx5_formNonneg_of
import Theorems.hex_69.hex_62.Thm_Formalism_FourierDecayAlt_P_TBBx5_form_cs
import Theorems.hex_9b.hex_a0.Thm_Formalism_FourierDecayAlt_P_TBBx5_form_re_nonneg
import Theorems.hex_99.hex_f3.Thm_Formalism_FourierDecayAlt_P_TBBx5_integral_four_at_place_of_parts
import Theorems.hex_10.hex_d8.Thm_Formalism_FourierDecayAlt_P_TBBx5_integral_three_at_place_of_parts
import Theorems.hex_a2.hex_95.Thm_Formalism_FourierDecayAlt_P_list_duality_level_group
import Theorems.hex_0a.hex_ed.Thm_Formalism_FourierDecayAlt_P_module_form_pos_compact_support
import Theorems.hex_07.hex_d4.Thm_Formalism_FourierDecayAlt_P_pb_formPos
import Theorems.hex_50.hex_4a.Thm_Formalism_FourierDecayAlt_P_size_standard_compact
import Theorems.hex_61.hex_62.Thm_Formalism_FourierDecayAlt_P_standard_pairing_of_heads
import Theorems.hex_a2.hex_d6.Thm_Formalism_FourierDecayAlt_P_vector_isomorphism_compact_support
import Theorems.hex_33.hex_a9.Thm_Formalism_FourierDecayAlt_P_vector_isomorphism_levels

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Lean Meta Elab Command
namespace Formalism.FourierDecayAlt.P.CptCopy
def special : List (Name × Name) :=
  [(`Formalism.FourierDecayAlt.P.pb_formPos, `Formalism.FourierDecayAlt.P.module_form_pos_compact_support),
   (`Formalism.FourierDecayAlt.P.list_duality_level_group, `Formalism.FourierDecayAlt.P.size_standard_compact),
   (`Formalism.FourierDecayAlt.P.vector_isomorphism_levels, `Formalism.FourierDecayAlt.P.vector_isomorphism_compact_support)]
def manual : List Name :=
  [`Formalism.FourierDecayAlt.P5.ThmPActual, `Formalism.FourierDecayAlt.KB.SizeStd, `Formalism.FourierDecayAlt.KB.VIso, `Formalism.FourierDecayAlt.P.PBL.FormPos,
   `Formalism.FourierDecayAlt.P.standard_pairing_of_heads,
   `Formalism.FourierDecayAlt.P.TBBx5.FormNonneg, `Formalism.FourierDecayAlt.P.TBBx5.form_re_nonneg, `Formalism.FourierDecayAlt.P.TBBx5.form_cs,
   `Formalism.FourierDecayAlt.P.TBBx5.formNonneg_of, `Formalism.FourierDecayAlt.P.CutBP.posAt_of_cpt, `Formalism.FourierDecayAlt.P.TBBx5.integral_three_at_place_of_parts,
   `Formalism.FourierDecayAlt.P.TBBx5.integral_four_at_place_of_parts, `Formalism.FourierDecayAlt.P.CutBP.truncated_limit_positivity_holds, `Formalism.FourierDecayAlt.P.CutBP.glGram]
def roots : List Name :=
  [`Formalism.FourierDecayAlt.P.CutBP.thmBpAt_main4, `Formalism.FourierDecayAlt.P.CutBP.germ_truncation_positive, `Formalism.FourierDecayAlt.P.CutBP.block_growth_bound_of_compact_coef,
   `Formalism.FourierDecayAlt.P.CutBP.nFTopFormAll_of_ptw, `Formalism.FourierDecayAlt.P.CutBP.top_identity_of_domination_limits, `Formalism.FourierDecayAlt.P.CutBP.nfPolFormAll_of_top]
def terminal (n : Name) : Bool := manual.contains n || (special.lookup n).isSome
def suffixed : Name → Name
  | .str p s => .str p (s ++ "Cpt")
  | n => .str n "Cpt"
def proposals (ci : ConstantInfo) : Array Name :=
  ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants) |>.getD #[])
partial def go (env : Environment) (n : Name) (st : NameSet × NameSet × Array Name) : NameSet × NameSet × Array Name :=
  let (seen, tainted, order) := st
  if seen.contains n || terminal n then st else
  let seen := seen.insert n
  match env.find? n with
  | none => (seen, tainted, order)
  | some ci =>
    let us := proposals ci
    let (seen, tainted, order) :=
      us.foldl (fun s c => if (`Formalism).isPrefixOf c then go env c s else s) (seen, tainted, order)
    if us.any (fun c => terminal c || tainted.contains c) then (seen, tainted.insert n, order.push n)
    else (seen, tainted, order)
def toCopy (env : Environment) : NameSet × Array Name :=
  let (_, tainted, order) := roots.foldl (fun s r => go env r s) ({}, {}, #[])
  (tainted, order)
def mapName (tainted : NameSet) (n : Name) : Name :=
  match special.lookup n with
  | some m => m
  | none => if manual.contains n || tainted.contains n then suffixed n else n
def subst (tainted : NameSet) (e : Expr) : Expr :=
  e.replace fun
    | .const n ls => some (.const (mapName tainted n) ls)
    | _ => none
end Formalism.FourierDecayAlt.P.CptCopy


