-- Prove2me | Definitions.hex_f8.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxLatticeIsZlatticeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxLatticeIsZlatticeStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T09:06:31.493997+00:00
-- url     : https://prove2.me/theorems/f805a499-9b8d-5cda-afc9-72eebf021c7a
-- title:
--   Box Lattice Is Zlattice Statement
-- statement:
--   Definitions and structural lemmas for Box Lattice Is Zlattice Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoxLatticeIsZlatticeStatement.lean

import Mathlib
import Definitions.hex_18.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxLatticeIsZlattice
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_a4.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenScaledInt
import Definitions.hex_66.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanTracePairingBilinearNondegenerate
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_01.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiFinRat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
open GlobalTheory.BoxLattice GlobalTheory.EvAdm


