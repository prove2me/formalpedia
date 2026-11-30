-- Prove2me | Definitions.hex_0c.hex_01.Def_BicausalOT_Basic
-- name    : BicausalOT_Basic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-26T08:32:39.156328+00:00
-- url     : https://prove2.me/theorems/0c018de1-1910-423f-affb-6d442b6e5d4b
-- title:
--   Basic
-- statement:
--   Definitions and structural lemmas for Basic, from KT. Wu (MaxWellApexLab/BicausalOT-palomar; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Bicausal optimal transport Bellman representation and measurable selection development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/MaxWellApexLab/BicausalOT-palomar/blob/3fe500ff64a75d7ab71b474d0c656d5471f62992/BicausalOT/Basic.lean

import Definitions.hex_7e.hex_65.Def_BicausalOT_Defs
import Definitions.hex_1b.hex_d1.Def_BicausalOT_Proposition1
import Definitions.hex_03.hex_03.Def_BicausalOT_LowerBound
import Definitions.hex_67.hex_f8.Def_BicausalOT_UpperBound
import Definitions.hex_00.hex_5e.Def_BicausalOT_ValueRepresentation
import Definitions.hex_92.hex_d5.Def_BicausalOT_Existence
import Definitions.hex_9d.hex_d6.Def_BicausalOT_DescriptiveSetTheory_AnalyticSet
import Definitions.hex_2a.hex_b7.Def_BicausalOT_DescriptiveSetTheory_LowerSemianalytic
import Definitions.hex_09.hex_56.Def_BicausalOT_DescriptiveSetTheory_Tree
import Definitions.hex_3d.hex_ad.Def_BicausalOT_DescriptiveSetTheory_JankovVonNeumann
import Definitions.hex_75.hex_84.Def_BicausalOT_DescriptiveSetTheory_Capacitability
import Definitions.hex_a6.hex_51.Def_BicausalOT_DescriptiveSetTheory_KernelIntegral
import Definitions.hex_8b.hex_ca.Def_BicausalOT_DescriptiveSetTheory_ProbabilityMeasurePolish
import Definitions.hex_94.hex_1a.Def_BicausalOT_DescriptiveSetTheory_LsaAlgebra
import Definitions.hex_b2.hex_e5.Def_BicausalOT_DescriptiveSetTheory_CouplingsCompact
import Definitions.hex_5b.hex_73.Def_BicausalOT_DescriptiveSetTheory_LintegralLsc
import Definitions.hex_52.hex_7b.Def_BicausalOT_DescriptiveSetTheory_MeasurableSelection
import Definitions.hex_d7.hex_1a.Def_BicausalOT_DescriptiveSetTheory_EpsOptimalSelection
import Definitions.hex_f6.hex_f7.Def_BicausalOT_DescriptiveSetTheory_CouplingsUHC
import Definitions.hex_78.hex_33.Def_BicausalOT_DescriptiveSetTheory_LscIntegral
import Definitions.hex_d5.hex_71.Def_BicausalOT_MultiPeriod
import Definitions.hex_7b.hex_dc.Def_BicausalOT_MultiPeriodTopology
import Definitions.hex_85.hex_1e.Def_BicausalOT_FeasNonempty
import Definitions.hex_a4.hex_13.Def_BicausalOT_SemianalyticValue
import Definitions.hex_41.hex_5a.Def_BicausalOT_MeasurableStrategy
import Definitions.hex_32.hex_f1.Def_BicausalOT_LscBellman
import Definitions.hex_64.hex_cd.Def_BicausalOT_MeasurableFeasibleStrategy
set_option autoImplicit false


