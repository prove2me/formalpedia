-- Prove2me | Definitions.hex_30.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClozelCohomology_ContinuousEntryPairings_LocFixed
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClozelCohomology_ContinuousEntryPairings_LocFixed
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T12:50:36.78491+00:00
-- url     : https://prove2.me/theorems/30cbe090-e3c6-58f5-bda3-3e4c4653a5c3
-- title:
--   Loc Fixed
-- statement:
--   Definitions and structural lemmas for Loc Fixed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClozelCohomology/ContinuousEntryPairings/LocFixed.lean

import Mathlib
import Definitions.hex_53.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_GalUnitary
import Definitions.hex_36.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_GuDefs
import Definitions.hex_4c.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_CqStmt
import Theorems.hex_e7.hex_2a.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_bridge
import Theorems.hex_02.hex_c3.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_DominanceOrderLemmas_bridge
import Theorems.hex_77.hex_6b.Thm_Formalism_InvariantFactorPaths_PW_Top_intP
import Theorems.hex_4b.hex_ba.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FL_intK
import Theorems.hex_ce.hex_09.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_Herm4_iso
import Theorems.hex_e6.hex_f9.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_iso
import Theorems.hex_a7.hex_5e.Thm_GlobalTheory_AbLaw_SecOnR_compat
import Theorems.hex_da.hex_dd.Thm_GlobalTheory_FinWeil_IsHeis_iso
import Theorems.hex_ba.hex_12.Thm_GlobalTheory_Mem_EtaExt_compat
import Theorems.hex_9a.hex_82.Thm_GlobalTheory_PreUnif_IsPullMap_compat
import Theorems.hex_d3.hex_8f.Thm_GlobalTheory_Published_DiscreteSpectrumGL_iso
import Theorems.hex_35.hex_d4.Thm_GlobalTheory_WeightGen_HasGen_iso
import Theorems.hex_70.hex_48.Thm_GlobalTheory_WeilDeligne_IsFrobSS_iso
import Theorems.hex_21.hex_43.Thm_PI_LocLatEq_W_intP
import Theorems.hex_1b.hex_40.Thm_ReciprocityTheory_AnForm_R_WData_compat
import Theorems.hex_62.hex_a0.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_intK
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.ConjAut
open UpperTheory.V UpperTheory.V.Af
structure Tools : Prop where
  litN : GlobalTheory.Mem.LiteralAutomorphy.LitN
  descU : UpperTheory.V.Published.DescentUnitary
  sol : SolDescent
  galU : GalUnitary
  csdOf : CsdOf
  bridge : AutBridge
  algCyc : AlgOfCyc
  twi : Twi
  exC : ExC
  compat : CompatCsd
  iso : IsoOfFrob
  satFrob : SatFrob
  satLoc : SatLoc
  locC : LocCompC
  locFixed : LocFixed
  wdAway : WDAway
  satK : SatK
  levelK : LevelK
  pureK : PureK
  intK : IntK
  cardK : CardK
  levelP : UpperTheory.V.Br.LevelP
  pureP : UpperTheory.V.Br.PureP
  intP : UpperTheory.V.Br.IntP
  cardP : UpperTheory.V.Br.CardP
end GlobalTheory.ConjAut


