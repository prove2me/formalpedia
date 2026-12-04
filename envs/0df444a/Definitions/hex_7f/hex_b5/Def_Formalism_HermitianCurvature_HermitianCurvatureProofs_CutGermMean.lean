-- Prove2me | Definitions.hex_7f.hex_b5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermMean
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermMean
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T13:58:51.925953+00:00
-- url     : https://prove2.me/theorems/7fb5ff92-2b0a-566d-853f-13d8e87232c2
-- title:
--   Cut Germ Mean
-- statement:
--   Definitions and structural lemmas for Cut Germ Mean, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGermMean.lean

import Definitions.hex_e7.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermParts
import Definitions.hex_54.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairingTriangular
import Definitions.hex_80.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AverageOne
import Definitions.hex_70.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeanBoundsLimits
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_ff.hex_4f.Thm_Formalism_FourierDecayAlt_P_PBK_GermD_memLp_mainD
import Theorems.hex_9d.hex_08.Thm_Formalism_FourierDecayAlt_P_PBK_memLp_cvec
import Theorems.hex_e1.hex_f6.Thm_Formalism_FourierDecayAlt_P_PBK_memLp_mainD
import Theorems.hex_1e.hex_78.Thm_Formalism_FourierDecayAlt_P_invariantMeanExists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.crystallineComparison Filter Topology MeasureTheory
open scoped ComplexConjugate ENNReal InnerProductSpace
noncomputable section
open Classical
def bD {f : ℕ} (La : Submodule ℤ (V f)) [DiscreteTopology La] [IsZLattice ℝ La] :
    Module.Basis (Fin (Module.finrank ℤ La)) ℝ (V f) :=
  (Pi.basisFun ℝ (Fin (Module.finrank ℤ La))).map (PairingConjugationLemmas.Le La).symm
example {f : ℕ} (La : Submodule ℤ (V f)) [DiscreteTopology La] [IsZLattice ℝ La] :
    ∃ LIM : ((Submodule.span ℤ (Set.range (bD La))).toAddSubgroup → ℂ) → ℂ,
      IsMeanInf (Submodule.span ℤ (Set.range (bD La))).toAddSubgroup LIM :=
  Formalism.FourierDecayAlt.P.invariantMeanExists f _
section vec
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {s : ℕ} {β ε' : ℂ}
  {ut : ℂ → ℂ → H} {bt : ℂ → H} {SS : ℝ}
def uL (hG : PBK.GermD s β ε' ({()} : Finset Unit) (fun _ => ut) (fun _ => bt) SS) (x : ℂ) :
    Lp H 2 (volume : Measure ℂ) :=
  if hx : x ≠ 0 then
    ((PBK.memLp_cvec s ut x hx).1 (hG.memU () (Finset.mem_singleton_self _) x hx)).toLp (PBK.cvec s ut x)
  else 0
def aL (hG : PBK.GermD s β ε' ({()} : Finset Unit) (fun _ => ut) (fun _ => bt) SS) (x : ℂ) :
    Lp H 2 (volume : Measure ℂ) :=
  if hx : x ≠ 0 then
    ((PBK.memLp_cvec s (fun x D => PBK.mainD s β ε' bt x D) x hx).1
      (hG.memLp_mainD (Finset.mem_singleton_self ()) x)).toLp (PBK.cvec s (fun x D => PBK.mainD s β ε' bt x D) x)
  else 0
variable (hG : PBK.GermD s β ε' ({()} : Finset Unit) (fun _ => ut) (fun _ => bt) SS)
end vec
end
end Formalism.FourierDecayAlt.P.CutBP


