-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_level_vocabulary_snapshots_advance
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T12:48:44.292519+00:00
-- url     : https://prove2.me/submissions/754f408c-5cc2-45dc-8e25-5483177d1414

import Definitions.hex_62.hex_3f.Def_DynApproxIdx_Main_NativeParseLevelVocabularySnapshots

open DynApproxIdx.Main.NativeParseLevelVocabularySnapshots

theorem solution : AdvanceSpec := by
  intro H xs snapshots global global' j x' snapshot' hhold hj hglobal hmodel hsnapshot
  intro j' hj'
  by_cases hsame : j' = j
  · subst j'
    simpa [Function.update] using And.intro hmodel hsnapshot
  · have hprior := hhold j' hj'
    simpa [Function.update_of_ne hsame] using
      And.intro hprior.1 (List.IsPrefix.trans hprior.2 hglobal)

