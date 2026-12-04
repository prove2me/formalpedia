-- Prove2me | Definitions.hex_93.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHFrameDtPackPre
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHFrameDtPackPre
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T10:51:38.207247+00:00
-- url     : https://prove2.me/theorems/93124936-fc0d-5f30-8c5f-c0ba454a93b5
-- title:
--   Exists HFrame Dt Pack Pre
-- statement:
--   Definitions and structural lemmas for Exists HFrame Dt Pack Pre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHFrameDtPackPre.lean

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_c3.hex_3e.Def_Development_AutomorphicArithmetic_WeightCongruences_ProdNegOneZpow
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_99.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyHostHeckeCharacterFrameStatement
import Definitions.hex_15.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueDtPackRelDet
import Theorems.hex_b7.hex_7d.Thm_GlobalTheory_HostSplit_split_of_one_mod
import Theorems.hex_7e.hex_81.Thm_GlobalTheory_T_nonempty_hostHeckeCharacterFrame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr Classical
namespace GlobalTheory.Mem.Pre
variable (B : Pre)
theorem splitsC_level {p : ℕ} (hp : p ∈ B.host.levelPrimes) : SplitsC B.host.E p :=
  (GlobalTheory.HostSplit.split_of_one_mod B.R B.host p (B.level_cond p hp).1 (B.level_cond p hp).2).1
theorem splitsC_g (k : Fin 2) : SplitsC B.host.E (B.host.g k) := B.splitsC_level (B.host.g_level k)
theorem splitsC_pde : SplitsC B.host.E B.host.pde := B.splitsC_level B.host.pde_level.1
theorem splitsC_pde' : SplitsC B.host.E B.host.pde' := B.splitsC_level B.host.pde_level.2
def EvenExp : Prop := ∀ j, UpperTheory.MUQ (embPsi B.host) (fun τ : B.R.Psi => (B.hc τ).e j)
theorem nonempty_hframe (h : B.EvenExp) : Nonempty (HFrame B.host fun j τ => (B.hc τ).e j) :=
  GlobalTheory.T.nonempty_hostHeckeCharacterFrame B.R B.host _ B.splitsC_g B.splitsC_pde B.splitsC_pde' (fun j τ => (B.hc τ).e_int j) h
def hframe (h : B.EvenExp) : HFrame B.host fun j τ => (B.hc τ).e j := Classical.choice (B.nonempty_hframe h)
def dtPack (h : B.EvenExp) : DtPack B.host := trueDtPack (B.hframe h)
end GlobalTheory.Mem.Pre
namespace GlobalTheory.Mem.Chr
end GlobalTheory.Mem.Chr
end


