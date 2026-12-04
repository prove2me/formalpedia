-- Prove2me | Definitions.hex_d1.hex_29.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DilationDecomposition_FirstCountableGR
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DilationDecomposition_FirstCountableGR
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T02:51:09.452909+00:00
-- url     : https://prove2.me/theorems/d12946e0-11c7-5f90-aade-7576aa7c8b5f
-- title:
--   First Countable GR
-- statement:
--   Definitions and structural lemmas for First Countable GR, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/DilationDecomposition/FirstCountableGR.lean

import Definitions.hex_df.hex_37.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DilationDecomposition_LocDerBig
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
namespace PositivityTheory.SiegelWeilFormula.Kdil
instance firstCountable_GR (n : ℕ) : FirstCountableTopology (GR n) := by
  haveI : FirstCountableTopology (M2 n) :=
    inferInstanceAs (FirstCountableTopology (Fin n ⊕ Fin n → Fin n ⊕ Fin n → ℂ))
  haveI : FirstCountableTopology (M2 n)ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.isEmbedding.firstCountableTopology
  haveI : FirstCountableTopology (GL (Fin n ⊕ Fin n) ℂ) := Units.isEmbedding_embedProduct.firstCountableTopology
  exact Topology.IsEmbedding.subtypeVal.firstCountableTopology
end PositivityTheory.SiegelWeilFormula.Kdil
end


