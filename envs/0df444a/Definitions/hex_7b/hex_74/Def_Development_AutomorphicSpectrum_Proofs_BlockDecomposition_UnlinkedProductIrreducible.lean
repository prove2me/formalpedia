-- Prove2me | Definitions.hex_7b.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnlinkedProductIrreducible
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnlinkedProductIrreducible
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T03:31:28.55969+00:00
-- url     : https://prove2.me/theorems/7b74fed5-64ba-5aa6-b867-79af1660a02b
-- title:
--   Unlinked Product Irreducible
-- statement:
--   Definitions and structural lemmas for Unlinked Product Irreducible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnlinkedProductIrreducible.lean

import Mathlib
import Definitions.hex_68.hex_a8.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_CuspStdSubGeneric
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_85.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjacentQuotientOfTwoSegment
import Definitions.hex_34.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwoSegmentNongenericQuotient
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
namespace GlobalTheory.CompanionTheory.BZSeg.Unlinked
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
def subIncl (π : Representation ℂ (GL (Fin N) k) V) (S : Subrepresentation π) :
    S.toRepresentation.IntertwiningMap π where
  toLinearMap := S.toSubmodule.subtype
  isIntertwining' := fun _ => rfl
def quotProj {W : Type} [AddCommGroup W] [Module ℂ W] (π : Representation ℂ (GL (Fin N) k) V)
    (σ : Representation ℂ (GL (Fin N) k) W) (f : σ.IntertwiningMap π) :
    π.IntertwiningMap (GlobalTheory.CompanionTheory.BZSeg.TwoSeg.quotRep π σ f) where
  toLinearMap := (LinearMap.range f.toLinearMap).mkQ
  isIntertwining' := fun _ => rfl
end GlobalTheory.CompanionTheory.BZSeg.Unlinked
end


