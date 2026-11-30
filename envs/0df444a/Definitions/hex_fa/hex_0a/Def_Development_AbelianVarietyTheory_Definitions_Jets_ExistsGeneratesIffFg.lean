-- Prove2me | Definitions.hex_fa.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Jets_ExistsGeneratesIffFg
-- name    : Development_AbelianVarietyTheory_Definitions_Jets_ExistsGeneratesIffFg
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T21:00:58.534871+00:00
-- url     : https://prove2.me/theorems/fa0a1f5d-cb0d-557a-b4c6-400a6554ab49
-- title:
--   Exists Generates Iff Fg
-- statement:
--   Definitions and structural lemmas for Exists Generates Iff Fg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Jets/ExistsGeneratesIffFg.lean

import Mathlib
import Definitions.hex_58.hex_cb.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntegralExtensionOfRegR1
import Definitions.hex_eb.hex_84.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_SWEqSOf
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_c1.hex_ef.Thm_Formalism_L2_Pj_l2Norm_nonneg_bis
import Theorems.hex_3b.hex_77.Thm_Formalism_L2_Pj_l2Norm_smul_alt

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
namespace GlobalTheory.PlusRec
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra NumberField IsDedekindDomain Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
abbrev NormDatum (B : WeightFamilies.Prov D) := GlobalTheory.RunIn.SecNorm B
def NormDatum.sup (B : WeightFamilies.Prov D) : NormDatum B := GlobalTheory.RunIn.SecNorm.sup B
namespace NormDatum
variable (n : NormDatum B)
abbrev B' : WeightFamilies.Prov D := GlobalTheory.RunIn.SecNorm.base n
abbrev X' (X : PJ D B P j) (E : PtExt X) (hM : IntAtExt X E) : PJ D n.B' P j := xplusN n.N n.h0 n.h1 n.h2 n.h3 n.h4 X E hM
abbrev S' (S : Scal B) : Scal n.B' := scalarsWithNorm n.N n.h0 n.h1 n.h2 n.h3 n.h4 S
abbrev G' {ka wL wF : WeightFamilies.Wt D j} {X : PJ D B P j} (G : GlobalFamilyData X ka wL wF) (E : PtExt X) (hM : IntAtExt X E) :
    GlobalFamilyData (n.X' X E hM) ka wL wF := gd2XplusN n.N n.h0 n.h1 n.h2 n.h3 n.h4 G E hM
end NormDatum
def Generates (X : PJ D B P j) (s : 𝓞 B.KO) (w : WeightFamilies.Wt D j) {n : ℕ} (gens : Fin n → B.Cusp j w) : Prop :=
  Submodule.span (𝓞 B.KO) (Set.range gens) = X.WWc s w
example (B : WeightFamilies.Prov D) :
    NormDatum.B' (B := B) ⟨B.l2NormAlt, B.l2Norm_nonneg_bis, B.l2Norm_eq_zero_iff, B.l2Norm_smul_alt, B.l2Norm_add_le', B.l2Norm_le_supNorm_alt⟩ = B := rfl
example (B : WeightFamilies.Prov D) : (NormDatum.sup B).B'.l2NormAlt = (NormDatum.sup B).B'.supN := rfl
end GlobalTheory.PlusRec


