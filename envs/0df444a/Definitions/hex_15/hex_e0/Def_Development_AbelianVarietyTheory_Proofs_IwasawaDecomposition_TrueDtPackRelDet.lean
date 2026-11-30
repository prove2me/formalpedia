-- Prove2me | Definitions.hex_15.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueDtPackRelDet
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueDtPackRelDet
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T05:53:44.801154+00:00
-- url     : https://prove2.me/theorems/15e07938-db5f-597c-a403-48cdaab920cb
-- title:
--   True Dt Pack Rel Det
-- statement:
--   Definitions and structural lemmas for True Dt Pack Rel Det, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TrueDtPackRelDet.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_e9.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TildeCharacterOnUnitaryStatement
import Definitions.hex_b0.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelativeLatticeDeterminantClassLawsStatement
import Theorems.hex_24.hex_30.Thm_GlobalTheory_T_relativeLatticeDeterminantClass_laws
import Theorems.hex_ff.hex_c7.Thm_GlobalTheory_T_tilde_character_on_unitary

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
namespace GlobalTheory.Mem.Chr
def trueDtPack {R : Ranks} {H : Formalism.BasicNotions.Host R} {e : Fin R.m → R.Psi → ℚ} (C : HFrame H e) : DtPack H :=
  letI := H.cmStar
  { Dt := DtT H
    instDt := inferInstance
    muTil := muTilT H C.mu0
    chiD := tildeD H C.chiPsi
    UO := UOT H
    chiD_UO := (GlobalTheory.T.tilde_character_on_unitary R H C.chiPsi C.isChi).1
    e1Dt := e1T H
    rest_detCharacter_on_unitary_eq := (GlobalTheory.T.tilde_character_on_unitary R H C.chiPsi C.isChi).2
    relDet := fun N L L' => relDetT H N L.1 L'.1
    relDet_self := fun N => (GlobalTheory.T.relativeLatticeDeterminantClass_laws R H N).1
    relDet_mul := fun N => (GlobalTheory.T.relativeLatticeDeterminantClass_laws R H N).2.1
    relDet_smul := fun N => (GlobalTheory.T.relativeLatticeDeterminantClass_laws R H N).2.2 }
end GlobalTheory.Mem.Chr


