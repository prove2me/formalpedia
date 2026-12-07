-- Prove2me | Definitions.hex_71.hex_26.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PFinInvMulInfGL
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PFinInvMulInfGL
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-07T21:22:56.307942+00:00
-- url     : https://prove2.me/theorems/712676f2-ea6e-53a4-9233-db96836e4c8b
-- title:
--   PFin Inv Mul Inf GL
-- statement:
--   Definitions and structural lemmas for PFin Inv Mul Inf GL, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PFinInvMulInfGL.lean

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_08.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_BridgeSt
import Definitions.hex_65.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CenterActsByScalarOnEigenformsStatement
import Definitions.hex_d3.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactConjugateRationalEntriesBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf finH TypeH)
open PositivityTheory.RgBcC.Bridge (along BridgeSt)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace PositivityTheory.Rg.BcB.CG.PAut
section Eig
variable {n : ℕ}
end Eig
section Tc
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
def infP (A : Matrix (Fin a) (Fin a) (Ad E)) : ℝ :=
  ∑ v, Real.posLog (⨆ p : Fin a × Fin a, ‖cV v (A p.1 p.2)‖ ^ 2)
def finP (A : Matrix (Fin a) (Fin a) (Ad E)) : ℝ :=
  ∑ᶠ w, Real.posLog (⨆ p : Fin a × Fin a, ‖cW w (A p.1 p.2)‖)
end Tc
section Cm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
end Cm
end PositivityTheory.Rg.BcB.CG.PAut
end


