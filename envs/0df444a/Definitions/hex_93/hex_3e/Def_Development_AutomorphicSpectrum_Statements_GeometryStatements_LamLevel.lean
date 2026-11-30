-- Prove2me | Definitions.hex_93.hex_3e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_LamLevel
-- name    : Development_AutomorphicSpectrum_Statements_GeometryStatements_LamLevel
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T10:09:11.691536+00:00
-- url     : https://prove2.me/theorems/933e9a0c-c04f-4996-909c-2bb723541c00
-- title:
--   Lam Level
-- statement:
--   Definitions and structural lemmas for Lam Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/GeometryStatements/LamLevel.lean

import Mathlib
import Definitions.hex_d8.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TraceWedgePairingPerfectRationalForms
import Definitions.hex_98.hex_f4.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AbsAZero
import Definitions.hex_f2.hex_19.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_MeanLogS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.abelian₂
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def LamLevel : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (D : D7) (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E) (Dw : Datum H) (l : Level H)
    (Xo : Moduli Dw l) (c : Coeff l) (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ D.R.r) (V : HSp D)
    (dict : ∀ σ : c.F →+* ℂ, GA D V → Σ k, Frame ((U σ).X k).Ψ D.R.r), LevelLaws U V dict →
    ∀ (large₂ : SizeData₂ D) (a : (D.host.E →+* ℂ) × ℕ → ℕ) (n : ℕ), Dom a n → ∀ S L : ℝ, SizeRows D l.M S L →
    (absA Dw a : ℝ) + D.R.f * D.R.r * n ≤ S →
    ∀ (N : ℕ) (b : Module.Basis (Fin N) c.F (cusp Xo c U a n)),
      letI : StarRing c.F := starRingOfComm
      Formalism.NormVectorIdentities.Items.LamS (latCoord U a n b)
        (fun v => Formalism.L2.DIV.frameOf
          (gramAt U V dict (lieFac Dw (xiR D) a) (fun i => (b i : Rul Xo c)) v.embedding))
        (lamConst C D.R.f D.R.r L (dE D.host.E) large₂.logOm S)
end GlobalTheory.CompanionTheory.Ar.abelian₂


