-- Prove2me | Definitions.hex_1e.hex_eb.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ReBaseMain
-- name    : Development_AutomorphicArithmetic_LocalEmbeddings_ReBaseMain
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:13:36.051481+00:00
-- url     : https://prove2.me/theorems/1eeb2936-6fd3-590f-9ff9-730b0cfd3acf
-- title:
--   Re Base Main
-- statement:
--   Definitions and structural lemmas for Re Base Main, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ReBaseMain.lean

import Mathlib
import Definitions.hex_fc.hex_b4.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ReBaseUniq
import Definitions.hex_32.hex_d1.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ReBaseReal
import Definitions.hex_2a.hex_e5.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ReBaseArch
import Definitions.hex_c3.hex_39.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ReBaseZeta
import Definitions.hex_99.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedDataRestrictionUnique
import Definitions.hex_24.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedLocalIsomorphismScalars
import Definitions.hex_34.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceCharacterComponentSmoothUnitaryConductStatement
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_ba.hex_15.Thm_GlobalTheory_AdelicU_splitPrime_under
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
namespace GlobalTheory.ReBase
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {B : Base F E} {a a' : ℕ} {G : Geo σ a a'} {X : Chars F E} {V : Spc F E a} {V' : Spc F E a'} {Z : Spc F E (a + a')}
variable (B G V V' Z) in

def kapId : (AE F E)ˣ :=
  ∏ v : B.P, locIdele F (splitPrime (B.τ v))
    (Units.map (complMap (splitPrime_under (B.τ v))).toMonoidHom (kap G V V' Z v.1))
variable {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
end GlobalTheory.ReBase
end


