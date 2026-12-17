-- Prove2me | Definitions.hex_84.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootGeneratorsGenerateAdapted
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootGeneratorsGenerateAdapted
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:42:25.077642+00:00
-- url     : https://prove2.me/theorems/8433f8b3-2586-500b-8e86-3920d46d53b9
-- title:
--   Root Generators Generate Adapted
-- statement:
--   Definitions and structural lemmas for Root Generators Generate Adapted, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RootGeneratorsGenerateAdapted.lean

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_cd.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRootDivisorRelation
import Definitions.hex_8f.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedGramDualReverseStatement
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open CategoryTheory AlgebraicGeometry TopologicalSpace Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.R.FinalTheorems GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.CurvInterp
open scoped ComplexOrder
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.RootPotential
open GlobalTheory.GradedNorm GlobalTheory.HermFrame
def lnRoot {D : D7} (O : Setup D) (c : O.s.Comp) {σ : D.what₂.LL →+* ℂ} (G : EigMet O.s.T.Z (embOf O.κ.e σ))
    {p : Pts (O.var c) σ} (g : (O.Φ.C c).FrameAt p) (τ : D.what₂.Tau) (n : ℕ) : ℝ :=
  if h : n < O.S.Dw.mult (DV.tauEmb D τ) then Real.log (grSq (G.gram _ g (DV.tauEmb D τ)) ⟨n, h⟩)
  else if h' : O.S.Dw.mult (DV.tauEmb D τ) + O.S.Dw.mult (conjEmb (DV.tauEmb D τ)) - 1 - n <
      O.S.Dw.mult (conjEmb (DV.tauEmb D τ)) then
    -Real.log (grSq (G.gram _ g (conjEmb (DV.tauEmb D τ)))
      ⟨O.S.Dw.mult (DV.tauEmb D τ) + O.S.Dw.mult (conjEmb (DV.tauEmb D τ)) - 1 - n, h'⟩)
  else 0
end GlobalTheory.RootPotential


