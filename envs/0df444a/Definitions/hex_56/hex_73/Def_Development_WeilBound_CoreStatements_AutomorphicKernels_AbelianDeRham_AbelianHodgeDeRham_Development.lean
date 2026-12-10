-- Prove2me | Definitions.hex_56.hex_73.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_AbelianDeRham_AbelianHodgeDeRham_Development
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_AbelianDeRham_AbelianHodgeDeRham_Development
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T09:59:21.546487+00:00
-- url     : https://prove2.me/theorems/56733afe-9ae2-5eb3-a0b9-caced60c7a51
-- title:
--   Development
-- statement:
--   Definitions and structural lemmas for Development, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/AbelianDeRham/AbelianHodgeDeRham/Development.lean

import Mathlib
import Definitions.hex_c7.hex_02.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_AbelianDeRham_AbelianHodgeDeRham_H1DimGeAbelianDim
import Definitions.hex_86.hex_12.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_CubeTheorem_SchemeModels
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Theorems.hex_8e.hex_68.Thm_GlobalTheory_EndCalc_Rep_cmp
import Theorems.hex_f4.hex_c1.Thm_GlobalTheory_FrameCmp_Bas_cmp
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_7b.hex_64.Thm_GlobalTheory_UT_CoefVal_HV_cmp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.CechDR
namespace MainStatements.Hodge.Free
structure Chapters : Prop where
  dict : DictSt
  cx : CxSt
  low : DictSt → LowSt
  htpy : CxSt → HtpySt
  qcalc : CxSt → QCalcSt
  fubini : CxSt → FubiniSt
  affacyc : CxSt → HtpySt → AffAcycSt
  descent : CxSt → HtpySt → QCalcSt → FubiniSt → AffAcycSt → DescentSt
  sysbc : DescentSt → LowSt → SysBCSt
  stein : SteinSt
  cot : CotSt
  par : CotSt → SteinSt → ParSt
  axo : DescentSt → LowSt → SysBCSt → SteinSt → AxOSt
  axform : CotSt → SteinSt → ParSt → AxFormSt
  cmp : CxSt → CmpSt
  fincoh : CmpSt → FinCohSt
  van : CxSt → CmpSt → VanSt
  perfnoeth : CxSt → DictSt → PerfNoethSt
  perfbase : PerfBaseSt
  perfh1 : PerfectH1BaseChange
  perfh2 : PerfectH2FromFibres
  wedgeof : LowSt → WedgeOfSt
  hopffield : CxSt → DictSt → LowSt → HopfFieldSt
  oneform : OneFormCohSt
  twoform : TwoFormCohSt
  closed : TwoFormCohSt → ClosedSt
  lift : OneFormCohSt → TwoFormCohSt → LiftSt
  alt : OneFormCohSt → TwoFormCohSt → AltSt
  hyp2 : OneFormCohSt → TwoFormCohSt → H2FieldHypothesis
  hopf : HtpySt → QCalcSt → FubiniSt → AffAcycSt → DescentSt → LowSt → AxOSt → HopfSt
  bi : DescentSt → LowSt → SteinSt → ParSt → AxOSt → AxFormSt → BiSt
  formbc : SteinSt → ParSt → FormBCSt
  oside : DescentSt → LowSt → SysBCSt → PerfSt → SteinSt → H1StructureBundle → WedgeFieldSt → HopfSt → PerfectH1BaseChange → PerfectH2FromFibres → WedgeOfSt → OBCSt ∧ WedgeSt
  perf : GlobalTheory.SpreadingModels.SchemeModels → GlobalTheory.SpreadingModels.Spreads (fun _ _ f => Smooth f) → GlobalTheory.SpreadingModels.Spreads (fun _ _ f => IsProper f) → DescentSt → LowSt → SysBCSt → FinCohSt → PerfNoethSt → PerfBaseSt → PerfSt
  hopfle : CxSt → DictSt → LowSt → HopfLeSt
  h1le : DescentSt → LowSt → SteinSt → VanSt → HopfSt → HopfLeSt → PositivityTheory.ObstructionTrivialLocus.H1StructureDimLe
  wedgefield2 : DescentSt → LowSt → SteinSt → H1StructureFieldDim → VanSt → HopfSt → HopfFieldSt → WedgeFieldSt
  noprim : DescentSt → LowSt → SteinSt → AxOSt → WedgeFieldSt → NoPrimSt
  smalllift : DescentSt → LowSt → SysBCSt → AxOSt → NoPrimSt → SmallLiftSt
  perfvb : PerfVBSt
  h1all : DescentSt → LowSt → SysBCSt → PerfSt → SteinSt → H1StructureFieldDim → SmallLiftSt → PerfVBSt → H1StructureBundle
  flatbc : DescentSt → LowSt → SysBCSt → FlatBCSt
  feweqn : FewEqSt
  stalkdim : StalkDimSt
  h1ge : PositivityTheory.ObstructionTrivialLocus.TrivLocus → PositivityTheory.ObstructionTrivialLocus.KFinite → FlatBCSt → FewEqSt → StalkDimSt → H1DimGeAbelianDim
  h1field : FlatBCSt → PositivityTheory.ObstructionTrivialLocus.H1StructureDimLe → H1DimGeAbelianDim → H1StructureFieldDim
  final : SteinSt → ParSt → H1StructureBundle → DegenSt → WedgeHypSt → OBCSt → FormBCSt → GlobalTheory.Published.AbelianHodgeDeRham
end MainStatements.Hodge.Free


