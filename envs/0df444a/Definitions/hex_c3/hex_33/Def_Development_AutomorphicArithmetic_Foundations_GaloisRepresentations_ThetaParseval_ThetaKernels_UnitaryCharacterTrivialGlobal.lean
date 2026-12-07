-- Prove2me | Definitions.hex_c3.hex_33.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_UnitaryCharacterTrivialGlobal
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_UnitaryCharacterTrivialGlobal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:10:48.908678+00:00
-- url     : https://prove2.me/theorems/c333e095-7552-5699-b5cb-bda982dc9f35
-- title:
--   Unitary Character Trivial Global
-- statement:
--   Definitions and structural lemmas for Unitary Character Trivial Global, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/UnitaryCharacterTrivialGlobal.lean

import Definitions.hex_e3.hex_e8.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_UnitaryCharEqOneOfTrivialRationalSplitPlace
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Theorems.hex_68.hex_72.Thm_Formalism_L2_DIV_cT_add
import Theorems.hex_eb.hex_65.Thm_Formalism_L2_DIV_cT_smul
import Theorems.hex_d0.hex_34.Thm_GlobalTheory_SplitCharTrivial_cut_rf
import Theorems.hex_0d.hex_0c.Thm_GlobalTheory_SplitCharTrivial_cut_val
import Theorems.hex_8f.hex_df.Thm_GlobalTheory_SplitCharTrivial_exists_seq
import Theorems.hex_aa.hex_1b.Thm_GlobalTheory_SplitCharTrivial_map_cut
import Theorems.hex_b7.hex_de.Thm_GlobalTheory_SplitCharTrivial_map_sub_one
import Theorems.hex_35.hex_54.Thm_GlobalTheory_SplitCharTrivial_tendsto_UJ
import Theorems.hex_6c.hex_4a.Thm_GlobalTheory_SplitCharTrivial_tendsto_rf
import Theorems.hex_b9.hex_cc.Thm_GlobalTheory_SplitDetChar_cut_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
section
set_option linter.unusedSectionVars false
noncomputable section
namespace PositivityTheory.ThKW.SplitChar
open Filter Topology
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF
open GlobalTheory.UnRep GlobalTheory.SplitIdem
open GlobalTheory.SplitCharTrivial (cut cutH cut_val cT_add cT_smul rf tendsto_UJ tendsto_rf norm_cut cut_rf exists_seq map_sub_one map_cut)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ} {c : E ≃ₐ[F] E} {J : Matrix (Fin n) (Fin n) E}
local notation "σ" => (c : E →ₐ[F] E)
section Char
variable {ν : GAF (c : E →ₐ[F] E) J →* Circle}
end Char
section Refl
variable {P : Matrix (Fin n) (Fin n) E} (hP : P * P = P) (hJ : Formalism.UG.cT ((c : E →ₐ[F] E) : E →+* E) P * J = J * P)
end Refl
section Char
variable {ν : GAF (c : E →ₐ[F] E) J →* Circle}
end Char
end PositivityTheory.ThKW.SplitChar
open PositivityTheory.ThKW.SplitChar Filter Topology GlobalTheory.UnRep
open GlobalTheory.SplitCharTrivial (cut cutH cut_val cT_add cT_smul rf tendsto_UJ tendsto_rf norm_cut cut_rf exists_seq map_sub_one map_cut)
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
end
end


